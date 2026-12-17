import Proofs.convergence_mod_ideal

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Filter PowerSeries Matrix
variable {R R' A A' W n : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] [AddCommGroup W] [Fintype n]
  [DecidableEq n] {m m' : ℕ}
attribute [local instance 10000] Ring.toIntAlgebra AddCommGroup.toIntModule

def product_eval (I : Fin m → ℕ) : List (Fin m) := (List.finRange m).flatMap fun i => List.replicate (I i) i
theorem repeat_indices_count (I : Fin m → ℕ) (j : Fin m) : (product_eval I).count j = I j := by
  rw [product_eval, List.count_flatMap, ← Fin.sum_univ_def]; simp [List.count_replicate]
def nat_poly_bound_growth_bound_predicates (D : Fin m → AddMonoid.End W) (I : Fin m → ℕ) : AddMonoid.End W := ((product_eval I).map D).prod
variable {D : Fin m → AddMonoid.End W}
theorem diag_zero_eq_one : nat_poly_bound_growth_bound_predicates D 0 = 1 := by
  rw [nat_poly_bound_growth_bound_predicates, show product_eval 0 = [] from List.flatMap_eq_nil_iff.2 fun _ _ => rfl]; rfl
theorem add_apply_2 (h : ∀ i j, Commute (D i) (D j)) (I : Fin m → ℕ) (j : Fin m) : nat_poly_bound_growth_bound_predicates D (I + Pi.single j 1) = nat_poly_bound_growth_bound_predicates D I * D j := by
  rw [nat_poly_bound_growth_bound_predicates, ((List.perm_iff_count (l₂ := product_eval I ++ [j])).2 fun i => by
    by_cases e : j = i <;> simp [repeat_indices_count, e, List.count_singleton]).map D |>.prod_eq'
      (List.pairwise_map.2 (List.pairwise_of_forall h))]
  simp [nat_poly_bound_growth_bound_predicates]
namespace polynomial_function_family
variable (F : polynomial_function_family A) {F' : polynomial_function_family A'} (u : Fin m → A) (l : W →+ A) {δ : jacobian_criterion_structure A}
variable (D) in
def T : W →+ A where
  toFun w := F.S u fun I => l (nat_poly_bound_growth_bound_predicates D I w)
  map_zero' := by simp only [map_zero]; exact map_zero _
  map_add' v w := by simp only [map_add]; exact map_add (F.S u) _ _
def local_chart_structure_nonvanishing_interpolation (δ : jacobian_criterion_structure A) : Prop := δ F.π = 0 ∧ ∀ k, ∀ z ∈ F.J k, δ z ∈ F.J k
theorem height_data_distance : F.embed_to_r_vector.local_chart_structure_nonvanishing_interpolation col_diag_commute := ⟨derivative_of_constant_derivation_leibniz_expansion _, F.derivative_preserves_ideals⟩
theorem constant_coeff_pair (a : A) : (C a, a) ∈ to_onnf_abbrev constantCoeff := constantCoeff_C a
theorem ev_injective_second {z w : A⟦X⟧ × A} (h : z ∈ F.ev) (k : w ∈ F.ev) (e : z.1 - w.1 = 0) : z.2 = w.2 :=
  sub_eq_zero.1 (F.eval_constant_coeff (e ▸ (sub_mem h k : (z.1 - w.1, z.2 - w.2) ∈ _)))
theorem T_base_case (w : W) : F.T D 0 l w = l w := (F.S_zero_tuple _).trans (by rw [diag_zero_eq_one]; rfl)
variable {F u l}
theorem T_pair_in_subring {Γ : Subring (A × A')} (c : F.compatible_subring_structure F' Γ) {u' l'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hl : ∀ w, (l w, l' w) ∈ Γ) (w : W) :
    (F.T D u l w, F'.T D u' l' w) ∈ Γ := c.S hu fun _ => hl _
theorem T_derivation_formula (h : ∀ i j, Commute (D i) (D j)) (r : F.local_chart_structure_nonvanishing_interpolation δ) {α : Fin m → A} {ι : Type} [Fintype ι] {β : ι → A} {l' : ι → W →+ A}
    (e : ∀ w, δ (l w) = ∑ j, α j * l (D j w) - ∑ c, β c * l' c w) (w : W) :
    δ (F.T D u l w) = ∑ j, (α j + F.π * δ (u j)) * F.T D u l (D j w) - ∑ c, β c * F.T D u (l' c) w := by
  have c : ∀ I j, D j (nat_poly_bound_growth_bound_predicates D I w) = nat_poly_bound_growth_bound_predicates D I (D j w) := fun I j => DFunLike.congr_fun
    (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun i _ => h j i)).eq w
  refine (F.S_derivation_formula u _ δ r.1 r.2).trans ?_
  rw [show (fun I => δ (l (nat_poly_bound_growth_bound_predicates D I w))) = ∑ j, α j • (fun I => l (nat_poly_bound_growth_bound_predicates D I (D j w))) - ∑ c, β c • fun I => l' c (nat_poly_bound_growth_bound_predicates D I w) by
    ext I; simp [e, c]]
  simp only [map_sub, map_sum, map_smul, add_apply_2 h, add_mul, Finset.sum_add_distrib, smul_eq_mul]
  exact (sub_add_eq_add_sub _ _ _).trans rfl
def reindexed_product_function (u : Fin m → A) (i : Fin m) : A⟦X⟧ := C (u i) * X
theorem linear_poly_constant_coeff_zero (i : Fin m) : (reindexed_product_function u i, (0 : Fin m → A) i) ∈ to_onnf_abbrev constantCoeff := show constantCoeff (C (u i) * X) = 0 by simp
theorem linear_poly_eval (i : Fin m) : (reindexed_product_function u i, u i) ∈ F.ev := by simpa [reindexed_product_function] using mul_mem (F.ev_C (u i)) F.ev_coeff
theorem linear_poly_derivative (i : Fin m) : col_diag_commute (reindexed_product_function u i) = C (u i) := by rw [reindexed_product_function, col_diag_commute.leibniz, derivative_of_constant_derivation_leibniz_expansion, derivative_of_X]; simp
variable (F u l) in
theorem slice_by_index (h : ∀ i j, Commute (D i) (D j)) : ∃ L : W →+ A⟦X⟧, ∀ w, constantCoeff (L w) = l w ∧ (L w, F.T D u l w) ∈ F.ev ∧
    col_diag_commute (L w) = ∑ j, C (F.π * u j) * L (D j w) := ⟨F.embed_to_r_vector.T D (reindexed_product_function u) (C.toAddMonoidHom.comp l), fun w =>
  ⟨Eq.trans (T_pair_in_subring F.constant_coeff_relation linear_poly_constant_coeff_zero (l := C.toAddMonoidHom.comp l) (l' := l) (fun _ => constant_coeff_pair _) w) (F.T_base_case l w), T_pair_in_subring F.main_bad_prime_application linear_poly_eval (fun _ => F.ev_C _) w,
    (T_derivation_formula h F.height_data_distance (α := 0) (β := Empty.elim) (l' := Empty.elim) (fun _ => (derivative_of_constant_derivation_leibniz_expansion _).trans (by simp)) w).trans (by
      simp only [linear_poly_derivative, map_mul, Pi.zero_apply, zero_add, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]; rfl)⟩⟩
end polynomial_function_family

structure differential_matrix_data (R n : Type) [CommRing R] [Fintype n] (m : ℕ) where
  d : Fin m → jacobian_criterion_structure R
  B : Fin m → Matrix n n R
  mapped_G_satisfies_condition : ∀ i j f, d i (d j f) = d j (d i f)
  valuation_implies : ∀ i j, (B j).map (d i) + B j * B i = (B i).map (d j) + B i * B j
namespace differential_matrix_data
open polynomial_function_family
variable (a : differential_matrix_data R n m) (F : polynomial_function_family A) {F' : polynomial_function_family A'} (x : R →+* A) (u : Fin m → A) {δ : jacobian_criterion_structure A}
def derivation_as_end (i : Fin m) : AddMonoid.End R := (a.d i).toLinearMap.toAddMonoidHom
@[simp] theorem derivation_as_end_apply (i : Fin m) (f : R) : a.derivation_as_end i f = a.d i f := rfl
def count_in_set (i : Fin m) : AddMonoid.End (n → R) := AddMonoidHom.mk' (fun v => a.d i ∘ v + v ᵥ* a.B i) fun v w => by
  ext; simp only [add_vecMul, Pi.add_apply, Function.comp_apply, map_add]; ring
theorem matrix_derivation_end_apply (i : Fin m) (v : n → R) : a.count_in_set i v = a.d i ∘ v + v ᵥ* a.B i := rfl
theorem c_vertex_element (i j : Fin m) : Commute (a.derivation_as_end i) (a.derivation_as_end j) := AddMonoidHom.ext (a.mapped_G_satisfies_condition i j)
theorem derivation_matrix_product_levi {k : Type} (δ : jacobian_criterion_structure A) (M : Matrix k n A) (N : Matrix n n A) : (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j; simp [mul_apply, Finset.sum_add_distrib, add_comm, mul_comm]
theorem direct_sum_decomposition (i j : Fin m) : Commute (a.count_in_set i) (a.count_in_set j) := AddMonoidHom.ext fun v => funext fun c => by
  have e := fun i j => congrFun (congrFun (derivation_matrix_product_levi (a.d i) (of fun _ : Unit => v) (a.B j)) ()) c
  have := congrFun (congrArg (v ᵥ* ·) (a.valuation_implies i j)) c
  change ∀ i j, a.d i ((v ᵥ* a.B j) c) = (a.d i ∘ v ᵥ* a.B j) c + (v ᵥ* (a.B j).map (a.d i)) c at e
  change a.d i (a.d j (v c) + _) + ((a.d j ∘ v + v ᵥ* a.B j) ᵥ* a.B i) c = a.d j (a.d i (v c) + _) + ((a.d i ∘ v + v ᵥ* a.B i) ᵥ* a.B j) c
  simp only [map_add, e, add_vecMul, vecMul_add, vecMul_vecMul, Pi.add_apply, a.mapped_G_satisfies_condition i j] at this ⊢
  linear_combination this
theorem T_respects_smul [Module R W] (h : ∀ i j, Commute (D i) (D j)) (z : ∀ i (f : R) w, D i (f • w) = a.d i f • w + f • D i w)
    {l : W →+ A} (e : ∀ (f : R) w, l (f • w) = x f * l w) (f : R) (w : W) :
    F.T D u l (f • w) = F.T a.derivation_as_end u x f * F.T D u l w := by
  obtain ⟨L, hL⟩ := F.slice_by_index u l h
  obtain ⟨K, hK⟩ := F.slice_by_index u x a.c_vertex_element
  refine F.ev_injective_second (hL _).2.1 (mul_mem (hK f).2.1 (hL w).2.1)
    (F.integrable_zero_2 (g := fun p : R × W => L (p.1 • p.2) - K p.1 * L p.2) (fun p => ?_) (fun I t p => ?_) (f, w))
  · rw [map_sub, map_mul, (hL _).1, (hL _).1, (hK _).1, e]; exact sub_self _
  · convert sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (C (F.π * u j)) (add_mem (t (a.derivation_as_end j p.1, p.2)) (t (p.1, D j p.2)))
    rw [map_sub, col_diag_commute.leibniz, (hL _).2.2, (hL _).2.2, (hK _).2.2, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [z, map_add, derivation_as_end_apply]; ring
theorem bound_by_million_times_m_plus_one {f : R} {s : Finset (Fin m)} (h : ∀ i, a.d i f = if i ∈ s then 1 else 0) :
    F.T a.derivation_as_end u x f = x f + ∑ i ∈ s, F.π * u i := by
  obtain ⟨K, hK⟩ := F.slice_by_index u x a.c_vertex_element
  have k : ∀ (f : R) (c : A), col_diag_commute (K f) = C c → K f - (C (x f) + C c * X) = 0 := fun f c e => F.integrable_zero_2 (g := fun _ : Unit => _)
    (fun _ => by simp [(hK f).1]) (fun I _ _ => by
      rw [map_sub, map_add, e, col_diag_commute.leibniz, derivative_of_constant_derivation_leibniz_expansion, derivative_of_constant_derivation_leibniz_expansion, derivative_of_X]; simp) ()
  have o := k 1 0 (by simp [(hK _).2.2])
  rw [map_zero, zero_mul, add_zero, map_one x, map_one C, sub_eq_zero] at o
  exact (F.ev_injective_second (hK f).2.1 (add_mem (F.ev_C _) (mul_mem (F.ev_C _) F.ev_coeff)) (k f (∑ i ∈ s, F.π * u i)
    (by simp [(hK _).2.2, h, apply_ite K, o]))).trans (congrArg (x f + ·) (mul_one _))
def transfer_relation_c : R →+* A where
  __ := F.T a.derivation_as_end u x
  map_one' := (a.bound_by_million_times_m_plus_one F x u (s := ∅) fun i => (a.d i).map_one_eq_zero).trans (by simp)
  map_mul' := a.T_respects_smul F x u a.c_vertex_element (fun i f w => ((a.d i).leibniz f w).trans ((add_comm _ _).trans (congrArg (· + _)
    (mul_comm _ _)))) (map_mul x)
def la (b : n) : (n → R) →+ A := (x : R →+ A).comp (Pi.evalAddMonoidHom _ b)
def Y : Matrix n n A := of fun c b => F.T a.count_in_set u (la x b) (Pi.single c 1)
theorem dual_basis_action {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (j : Fin m) :
    a.transfer_relation_c F x u (t j) = x (t j) + F.π * u j := (a.bound_by_million_times_m_plus_one F x u (s := {j}) fun i => by simp [h]).trans (by simp)
theorem transform_zero_u : a.transfer_relation_c F x 0 = x := RingHom.ext (F.T_base_case _)
theorem transition_matrix_zero_u : a.Y F x 0 = 1 := Matrix.ext fun c b => (F.T_base_case _ _).trans (by
  by_cases e : c = b <;> simp [la, e, one_apply])
theorem bilinear_form_matrix_decomposition (v : n → R) (b : n) : F.T a.count_in_set u (la x b) v = (a.transfer_relation_c F x u ∘ v ᵥ* a.Y F x u) b := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  refine Finset.sum_congr rfl fun c _ => a.T_respects_smul F x u a.direct_sum_decomposition (fun i f w => funext fun c => ?_) (fun f w => map_mul x _ _) _ _
  simp [matrix_derivation_end_apply, smul_vecMul, mul_add, mul_comm, add_assoc, add_left_comm]
variable {F x u}
theorem subring_congruence_preservation {Γ : Subring (A × A')} (c : F.compatible_subring_structure F' Γ) {u'} {x' : R →+* A'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hx : ∀ f, (x f, x' f) ∈ Γ) :
    (∀ f, (a.transfer_relation_c F x u f, a.transfer_relation_c F' x' u' f) ∈ Γ) ∧ ∀ i j, (a.Y F x u i j, a.Y F' x' u' i j) ∈ Γ :=
  ⟨T_pair_in_subring c hu hx, fun _ _ => T_pair_in_subring c hu (fun _ => hx _) _⟩
theorem ideal_relation_map (f : A →+* A') (c : F.compatible_subring_structure F' (to_onnf_abbrev f)) :
    f.comp (a.transfer_relation_c F x u) = a.transfer_relation_c F' (f.comp x) (f ∘ u) ∧ (a.Y F x u).map f = a.Y F' (f.comp x) (f ∘ u) :=
  (a.subring_congruence_preservation c (x' := f.comp x) (u' := f ∘ u) (fun _ => rfl) fun _ => rfl).imp (fun h => RingHom.ext h) fun h => Matrix.ext h
theorem derivation_expansion_formula_commuting_derivation_matrices (r : F.local_chart_structure_nonvanishing_interpolation δ) {α : Fin m → A} (e : ∀ f, δ (x f) = ∑ j, α j * x (a.d j f)) :
    (∀ f, δ (a.transfer_relation_c F x u f) = ∑ j, (α j + F.π * δ (u j)) * a.transfer_relation_c F x u (a.d j f)) ∧ (a.Y F x u).map δ =
      (∑ j, (α j + F.π * δ (u j)) • (a.B j).map (a.transfer_relation_c F x u)) * a.Y F x u - a.Y F x u * ∑ j, α j • (a.B j).map x := by
  refine ⟨fun f => (T_derivation_formula a.c_vertex_element r (β := Empty.elim) (l' := Empty.elim) (fun f => (e f).trans (by simp)) f).trans
    (sub_zero _), Matrix.ext fun c b => (T_derivation_formula a.direct_sum_decomposition r (α := α) (β := fun c => (∑ j, α j • (a.B j).map x) c b) (l' := la x)
      (fun v => (e _).trans ?_) _).trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun _ _ => mul_comm _ _))⟩
  · simp only [Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    simp [la, matrix_derivation_end_apply, vecMul, dotProduct, mul_add, Finset.mul_sum, mul_comm, mul_left_comm]
  · rw [Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, bilinear_form_matrix_decomposition, show a.count_in_set j (Pi.single c 1) = a.B j c by ext i; by_cases e : i = c <;> simp [matrix_derivation_end_apply, e]]; rfl
theorem matrix_product_congruence_commuting_derivation_matrices {Γ : Subring (A × A')} {M N : Matrix n n A} {M' N' : Matrix n n A'} (h : ∀ i j, (M i j, M' i j) ∈ Γ)
    (k : ∀ i j, (N i j, N' i j) ∈ Γ) (i j : n) : ((M * N) i j, (M' * N') i j) ∈ Γ := by
  rw [mul_apply, mul_apply, prod_mk_sum]; exact sum_mem fun c _ => mul_mem (h i c) (k c j)
theorem gen (b : differential_matrix_data R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ)
    {y : R' →+* A} {u₀ v : Fin m' → A} (e : b.transfer_relation_c F y u₀ = x.comp η) (boolean_component_weight : ∀ k, a.transfer_relation_c F x u (t k) = x (t k) + F.π * v k)
    {M N : Matrix n n A} (s : b.Y F y u₀ * M = Γ.map x * N) : b.transfer_relation_c F y (u₀ + v) = (a.transfer_relation_c F x u).comp η ∧
      b.Y F y (u₀ + v) * M = Γ.map (a.transfer_relation_c F x u) * (a.Y F x u * N) := by
  obtain ⟨ρ, r1, r2⟩ := F.t_pow_r_eq (m := m)
  have height_zero_real : ρ 0 = 0 := F.reg _ ((r2 0).symm.trans (if_pos rfl))
  obtain ⟨V, hV⟩ : ∃ V : Fin m' → A⟦X⟧, ∀ k, F.embed_to_r_vector.root_set_union (constant_series_preserves_relation r1) (reindexed_product_function u) (fun I => C (x (nat_poly_bound_growth_bound_predicates a.derivation_as_end I (t k)))) = V k := ⟨_, fun _ => rfl⟩
  have C_map_subtype_commutes : F.compatible_subring_structure F.embed_to_r_vector (to_onnf_abbrev C) := relation_lifts_to_graph _ (fun k z n => by
    rw [embed_to_r_vector, RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.2 n, map_zero]) rfl
  have kernel_vanishes_on_range_complement : ∀ k, (C (u₀ k) + V k, u₀ k) ∈ to_onnf_abbrev constantCoeff := fun k => by
    have := F.constant_coeff_relation.root_set_union (constant_series_preserves_relation r1) r1 (fun _ => constant_coeff_pair _) (linear_poly_constant_coeff_zero (u := u)) fun I => constant_coeff_pair (x (nat_poly_bound_growth_bound_predicates a.derivation_as_end I (t k)))
    rw [hV, eval_series_zero_tuple, height_zero_real, zero_mul] at this
    simpa using add_mem (constant_coeff_pair (u₀ k)) this
  have eval_subst_valuation : ∀ k, (C (u₀ k) + V k, (u₀ + v) k) ∈ F.ev := fun k => add_mem (F.ev_C _) (show (_, _) ∈ _ by
    convert F.main_bad_prime_application.root_set_union (constant_series_preserves_relation r1) r1 (fun _ => F.ev_C _) (linear_poly_eval (u := u)) fun I => F.ev_C (x (nat_poly_bound_growth_bound_predicates a.derivation_as_end I (t k)))
    · exact (hV k).symm
    · refine sub_eq_zero.1 (F.reg _ ((mul_sub _ _ _).trans (sub_eq_zero.2 (add_left_cancel ((boolean_component_weight k).symm.trans
        ((F.S_decomposition r1 u _ r2).trans ?_))))))
      rw [diag_zero_eq_one]; rfl)
  obtain ⟨a1, a2⟩ := a.derivation_expansion_formula_commuting_derivation_matrices (u := reindexed_product_function u) (x := C.comp x) F.height_data_distance (α := 0) fun f => (derivative_of_constant_derivation_leibniz_expansion _).trans (by simp)
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := b.derivation_expansion_formula_commuting_derivation_matrices (u := fun k => C (u₀ k) + V k) (x := C.comp y) F.height_data_distance (α := 0) fun f => (derivative_of_constant_derivation_leibniz_expansion _).trans (by simp)
  obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := a.subring_congruence_preservation F.constant_coeff_relation (x := C.comp x) (x' := x) (linear_poly_constant_coeff_zero (u := u)) fun _ => constant_coeff_pair _
  obtain ⟨card_le_two_pow_T, block_matrix_assembly⟩ := b.subring_congruence_preservation F.constant_coeff_relation (x := C.comp y) (x' := y) kernel_vanishes_on_range_complement fun _ => constant_coeff_pair _
  obtain ⟨ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := a.subring_congruence_preservation F.main_bad_prime_application (x := C.comp x) (x' := x) (linear_poly_eval (u := u)) fun _ => F.ev_C _
  obtain ⟨le_two_pow_T, poly_struct_invariance⟩ := b.subring_congruence_preservation F.main_bad_prime_application (x := C.comp y) (x' := y) eval_subst_valuation fun _ => F.ev_C _
  have gl_lift_valuation_cover : ∀ k, col_diag_commute (a.transfer_relation_c F.embed_to_r_vector (C.comp x) (reindexed_product_function u) (t k)) = F.embed_to_r_vector.π * col_diag_commute (C (u₀ k) + V k) := fun k => by
    rw [show a.transfer_relation_c F.embed_to_r_vector (C.comp x) (reindexed_product_function u) (t k) = C _ + C F.π * V k from hV k ▸ F.embed_to_r_vector.S_decomposition (constant_series_preserves_relation r1) _ _ fun I => by
      rw [show F.embed_to_r_vector.co I = C (F.co I) from ((map_prod C _ _).trans (Finset.prod_congr rfl fun _ _ => C_map_subtype_commutes.dp _)).symm,
        ← map_zero C, ← apply_ite C, r2, map_mul]; rfl, map_add, map_add, col_diag_commute.leibniz, derivative_of_constant_derivation_leibniz_expansion, derivative_of_constant_derivation_leibniz_expansion, derivative_of_constant_derivation_leibniz_expansion, smul_zero, add_zero,
      zero_add, zero_add]; rfl
  rw [transform_zero_u] at a3
  rw [transition_matrix_zero_u] at a_le_t_minus_invR_times_J_with_Q
  rw [e] at card_le_two_pow_T
  simp only [Pi.zero_apply, zero_add, zero_smul, Finset.sum_const_zero, mul_zero, sub_zero, ← gl_lift_valuation_cover] at a1 a2 bound_iterated k_leq_R_bound
  generalize a.transfer_relation_c F.embed_to_r_vector (C.comp x) (reindexed_product_function u) = τ at *
  generalize b.transfer_relation_c F.embed_to_r_vector (C.comp y) _ = τ' at *
  obtain rfl : τ' = τ.comp η := RingHom.ext fun f => sub_eq_zero.1 (F.integrable_zero_2 (g := fun f => τ' f - τ (η f))
    (fun f => (map_sub _ _ _).trans (sub_eq_zero.2 ((card_le_two_pow_T f).trans (a3 _).symm))) (fun I s f => by
      convert sum_mem fun k (_ : k ∈ Finset.univ) => I.mul_mem_left (col_diag_commute (τ (t k))) (s (b.d k f))
      simp only [map_sub, bound_iterated, mul_sub, Finset.sum_sub_distrib, a1, h, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun j k => _ * (_ * (_ * τ (η (b.d k f)))))]) f)
  refine ⟨RingHom.ext fun f => F.ev_injective_second (le_two_pow_T f) (ackermann_bound_by_A (η f)) (sub_self _), ?_⟩
  generalize a.Y F.embed_to_r_vector (C.comp x) (reindexed_product_function u) = P at *
  generalize b.Y F.embed_to_r_vector (C.comp y) _ = Q at *
  have c0 : ∀ M : Matrix n n A, (M.map C).map col_diag_commute = 0 := fun M => Matrix.ext fun _ _ => derivative_of_constant_derivation_leibniz_expansion _
  have g : (Γ.map τ).map col_diag_commute + Γ.map τ * ∑ j, (F.embed_to_r_vector.π * col_diag_commute (reindexed_product_function u j)) • (a.B j).map τ =
      (∑ k, col_diag_commute (τ (t k)) • (b.B k).map (τ.comp η)) * Γ.map τ := by
    rw [show (Γ.map τ).map col_diag_commute = ∑ j, (F.embed_to_r_vector.π * col_diag_commute (reindexed_product_function u j)) • (Γ.map (a.d j)).map τ by
      ext i j : 2; simp [a1, Matrix.sum_apply], Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add τ), fl, a1, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_mul, ← smul_mul_assoc]
    congr 1; ext i j : 2; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
  have z : (Q * M.map C - Γ.map τ * (P * N.map C)).map col_diag_commute =
      (∑ k, col_diag_commute (τ (t k)) • (b.B k).map (τ.comp η)) * (Q * M.map C - Γ.map τ * (P * N.map C)) := by
    rw [Matrix.map_sub _ (map_sub (col_diag_commute (A := A))), derivation_matrix_product_levi, derivation_matrix_product_levi, derivation_matrix_product_levi, c0, c0, a2, k_leq_R_bound, mul_sub, ← mul_assoc _ (Γ.map τ), ← g]
    simp only [mul_zero, add_zero, add_mul, mul_assoc]
  refine Matrix.ext fun i j => F.ev_injective_second (matrix_product_congruence_commuting_derivation_matrices poly_struct_invariance (N := M.map C) (fun _ _ => F.ev_C _) i j) (matrix_product_congruence_commuting_derivation_matrices (M := Γ.map τ)
    (fun _ _ => ackermann_bound_by_A _) (matrix_product_congruence_commuting_derivation_matrices iterate_ack_four_le_ack_six (N := N.map C) fun _ _ => F.ev_C _) i j)
      (F.integrable_zero_2 (g := fun i => (Q * M.map C - Γ.map τ * (P * N.map C)) i j) (fun i => ?_) (fun I s i => ?_) i)
  · refine Eq.trans (sub_mem (matrix_product_congruence_commuting_derivation_matrices block_matrix_assembly (N := M.map C) (N' := M) (fun _ _ => constant_coeff_pair _) i j) (matrix_product_congruence_commuting_derivation_matrices (M := Γ.map τ)
      (M' := Γ.map x) (fun _ _ => a3 _) (matrix_product_congruence_commuting_derivation_matrices a_le_t_minus_invR_times_J_with_Q (N := N.map C) (N' := N) fun _ _ => constant_coeff_pair _) i j)) ?_
    rw [s, one_mul]; exact sub_self _
  · exact (congrArg (· ∈ I) (congrFun (congrFun z i) j)).mpr (sum_mem fun c _ => I.mul_mem_left _ (s c))
theorem cocycle_property {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (v : Fin m → A) :
    a.transfer_relation_c F x (u + v) = a.transfer_relation_c F (a.transfer_relation_c F x u) v ∧ a.Y F x (u + v) = a.Y F (a.transfer_relation_c F x u) v * a.Y F x u := by
  simpa using a.gen a (.id R) t (by simp [h]) (Γ := 1) (fun i => by
    rw [show (1 : Matrix n n R).map (a.d i) = 0 by ext c e; by_cases l : c = e <;> simp [l]]; simp [h]) rfl
    (a.dual_basis_action F _ v h) (M := 1) (N := a.Y F x u) (by simp)
theorem lift_compat_map_eq (b : differential_matrix_data R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ) {v : Fin m' → A}
    (boolean_component_weight : ∀ k, a.transfer_relation_c F x u (t k) = x (t k) + F.π * v k) : b.transfer_relation_c F (x.comp η) v = (a.transfer_relation_c F x u).comp η ∧
      b.Y F (x.comp η) v * Γ.map x = Γ.map (a.transfer_relation_c F x u) * a.Y F x u := by
  simpa only [zero_add, mul_one] using a.gen b η t h fl (b.transform_zero_u F _) boolean_component_weight (M := Γ.map x) (N := 1) (by simp [transition_matrix_zero_u])
end differential_matrix_data

end almost_complex_lattice_automorphic.weight_decomposition_data
