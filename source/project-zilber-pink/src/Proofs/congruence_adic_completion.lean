import Proofs.etale_lift_kernel_control
import Proofs.matrix_weight_support

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open Matrix filtration_structure_filtration_weight_decomposition Filter
open frobenius_lift_framework (graded_structure)
variable {n l m m' p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : matrix_inverse_data n m R} {a' : matrix_inverse_data n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : sq_matrix n A} {π : A}

theorem reflexivity_of_relation (x : R →+* A) : cell_lifting_data I x x := fun _ => (sub_self (x _)).symm ▸ I.zero_mem
theorem congruent_symm (h : cell_lifting_data I x x') : cell_lifting_data I x' x := fun f => neg_sub (x' f) _ ▸ I.neg_mem (h f)
theorem congruent_trans (h : cell_lifting_data I x x') (k : cell_lifting_data I x' x'') : cell_lifting_data I x x'' := fun f => sub_add_sub_cancel (x'' f) (x' f) _ ▸ I.add_mem (k f) (h f)
theorem congruent_of_ideal_le (h : weight_decomposition_data H a I x x' Y) (m : cell_lifting_data J x x') {k : ℕ} (e : I ^ k ≤ J) : weight_decomposition_data H a J x x' Y :=
  ⟨m, h.2.imp fun _ c => ⟨c.1, fun j => (c.2 (k * j)).mono fun _ c i i' => Ideal.pow_right_mono e j (pow_mul I k j ▸ c i i')⟩⟩
theorem ideal_relation_map {J : Ideal B} (τ : A →+* B) (h : weight_decomposition_data H a I x x' Y) (e : I.map τ ≤ J) : weight_decomposition_data H a J (τ.comp x) (τ.comp x') (Y.map τ) := by
  obtain ⟨h, q, c, d⟩ := h
  refine ⟨fun f => e (map_sub τ (x' f) _ ▸ Ideal.mem_map_of_mem τ (h f) :), τ ∘ q, fun K => by simpa using congrArg τ (c K),
    fun k => (d k).mono fun N c i j => ?_⟩
  have := Ideal.pow_right_mono e k (Ideal.map_pow τ I k ▸ Ideal.mem_map_of_mem τ (c i j))
  simpa [Matrix.sum_apply] using this
theorem ideal_pp_map (τ : A →+* B) : (Ideal.span {(p : A)}).map τ ≤ Ideal.span {(p : B)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
theorem taylor_eval_irrelevant_extra_data (h : weight_decomposition_data H a I x x' Y) (φ G) : weight_decomposition_data H ⟨a.t, a.d, a.A, φ, G⟩ I x x' Y := by
  have : cons_vector H ⟨a.t, a.d, a.A, φ, G⟩ = cons_vector H a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => simp only [cons_vector, ih]
  unfold weight_decomposition_data
  rw [this]
  exact h
theorem is_adic_complete_of_le_pow (h : IsAdicComplete J A) (l : J ≤ I) {k : ℕ} (e : I ^ k ≤ J) : IsAdicComplete I A := by
  have e' : ∀ j, I ^ ((k + 1) * j) ≤ J ^ j := fun j => pow_mul I _ j ▸ Ideal.pow_right_mono
    ((Ideal.pow_le_pow_right k.le_succ).trans e) j
  have : IsHausdorff I A := ⟨fun x c => h.haus x fun j => (c _).mono (Submodule.smul_mono_left (e' j))⟩
  have : IsPrecomplete I A := ⟨fun f c => (h.prec (f := fun j => f ((k + 1) * j)) fun u =>
    (c (Nat.mul_le_mul_left _ u)).mono (Submodule.smul_mono_left (e' _))).imp fun L u j =>
      (c (Nat.le_mul_of_pos_left j k.succ_pos)).trans ((u j).mono (Submodule.smul_mono_left (Ideal.pow_right_mono l j)))⟩
  constructor
theorem krull_intersection_zero (h : IsAdicComplete I A) {z : A} (e : ∀ k, z ∈ I ^ k) : z = 0 := h.haus z fun k => by simpa [SModEq.zero] using e k
theorem unit_of_one_minus_in_ideal (h : IsAdicComplete I A) {z : A} (e : z - 1 ∈ I) : IsUnit z := by
  simpa using Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I e) 1
theorem teichm_ller_lift_condition (hp : p.Prime) (r : IsRegular (p : A)) (r' : IsRegular π) (h : IsAdicComplete I A) (m : (p : A) ∈ I) (m' : π ∈ I)
    (e : ∀ j v, (p - 1) * v ≤ j → ∃ c ∈ I ^ ((j + 1) / 2), π ^ j = p ^ v * c) : subspace_data_structure p I π := by
  have : ∀ j, ∃ q ∈ I ^ ((j + 1) / 2), (j + 1).factorial • q = π ^ j := fun j => by
    have := Fact.mk hp
    obtain ⟨c, c1, c2⟩ := e j _ (Nat.le_of_lt_succ (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p j.succ_ne_zero))
    obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (Nat.coprime_ordCompl hp (Nat.factorial_ne_zero (j + 1)))).intCast (R := A)
    obtain ⟨u, hu⟩ := (isUnit_of_mul_isUnit_right (unit_of_one_minus_in_ideal h (z := t * _) (by
      rw [← st, sub_add_cancel_right, Int.cast_natCast]; exact I.neg_mem (I.mul_mem_left s m)))).exists_right_inv
    refine ⟨u * c, Ideal.mul_mem_left _ u c1, ?_⟩
    rw [c2, nsmul_eq_mul, ← Nat.factorization_def _ hp]
    nth_rw 1 [← Nat.ordProj_mul_ordCompl_eq_self (j + 1).factorial p]
    rw [Int.cast_natCast] at hu
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc _ u, hu, one_mul]
  choose q h1 h2 using this
  exact ⟨r, r', h, m, m', q, h2, fun j => Ideal.pow_le_self (by omega) (h1 _), fun k => eventually_atTop.2 ⟨2 * k, fun j e =>
    Ideal.pow_le_pow_right (by omega) (h1 j)⟩⟩
theorem teichmuller_lift_p_odd_prime (hp : p.Prime) (h3 : 3 < p) (h : p_adic_complete_regular p A) : subspace_data_structure p (Ideal.span {(p : A)}) p :=
  have m := Ideal.mem_span_singleton_self (p : A)
  teichm_ller_lift_condition hp h.1 h.1 h.2 m m fun j v e => have : 2 * v ≤ j := (Nat.mul_le_mul_right v (by omega)).trans e
    ⟨p ^ (j - v), Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow m _), by rw [← pow_add, Nat.add_sub_cancel' (by omega)]⟩
theorem lift_congruence_comp {φ : R →+* R} {ψ : A →+* A} (h : Lift p φ) (k : Lift p ψ) : cell_lifting_data (Ideal.span {(p : A)}) (x.comp φ) (ψ.comp x) := fun f => by
  have := sub_mem (k (x f)) (ideal_pp_map x (Ideal.mem_map_of_mem x (h f)))
  rwa [map_sub, map_pow, sub_sub_sub_cancel_right] at this
theorem box_projection_property (o : a.base_change_data p H μ Λ) (m : (p : A) ∈ I) (h : cell_lifting_data I x x') {k : ℕ} (e : I ^ k ≤ Ideal.span {π ^ 2})
    (d : ∀ i, π ∣ x' (a.t i) - x (a.t i)) (f : R) : π ^ 2 ∣ x' f - (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i))) := by
  let q := Ideal.Quotient.mk (Ideal.span {π ^ 2})
  let y : R →+* A ⧸ Ideal.span {π ^ 2} :=
    { toFun f := q (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i)))
      map_one' := by simp
      map_zero' := by simp
      map_add' f g := by simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
      map_mul' f g := (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by
        convert sq π ▸ mul_dvd_mul (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i f)))
          (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i g))) using 1
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring))).symm }
  have c : ∀ z ∈ I, q z ∈ I.map q := fun _ => Ideal.mem_map_of_mem q
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun ((o.etale_and_subring _ (I.map q) (is_adic_complete_of_le_pow (J := ⊥) (k := k)
    inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (e.trans Ideal.mk_ker.ge)))
    (map_natCast q p ▸ c _ m) (q.comp x) (fun i => q (x' (a.t i))) fun i => c _ (h _)).unique (y₁ := q.comp x') (y₂ := y)
      ⟨fun f => c _ (h f), fun _ => rfl⟩ ⟨fun f => c (x f + _ - x f) (by
        rw [add_sub_cancel_left]; exact I.sum_mem fun i _ => I.mul_mem_left _ (h _)), fun j => congrArg q (by simp [o.dt])⟩) f))

variable (p H μ Λ) in
structure hensel_lift_structure : Prop where
  hp : p.Prime ∧ 3 < p
  h_mu_property : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → hypothesis_structure_nonzero_weights H μ A
  ty : ∀ m (R : Type) [CommRing R] (a : matrix_inverse_data n m R), a.base_change_data p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x x', subspace_data_structure p I π →
    cell_lifting_data (Ideal.span {π}) x x' → (∃! Y, weight_decomposition_data H a I x x' Y) ∧ ∀ Y, weight_decomposition_data H a I x x' Y → weight_condition_and_lattice_diff H Λ Y ∧ algebraic_group_decomposition.comparison_condition (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', weight_condition_and_lattice_diff H Λ Y' ∧ Y * weight_condition_commute_frobenius p H μ A = weight_condition_commute_frobenius p H μ A * Y') ∧
    ∀ x'' Y', cell_lifting_data (Ideal.span {π}) x' x'' → weight_decomposition_data H a I x' x'' Y' → weight_decomposition_data H a I x x'' (Y' * Y)
  nat : ∀ m (R : Type) [CommRing R] (a : matrix_inverse_data n m R), a.base_change_data p H μ Λ → ∀ (A : Type) [CommRing A] m' (R' : Type) [CommRing R']
    (a' : matrix_inverse_data _ m' R') Λ' (η : R' →+* R) Γ, a'.base_change_data p H μ Λ' → (∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y',
    subspace_data_structure p I π → cell_lifting_data (Ideal.span {π}) x x' → weight_decomposition_data H a I x x' Y → weight_decomposition_data H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
  gl_int_to_matrix_R : ∀ m (R : Type) [CommRing R] (a : matrix_inverse_data n m R), a.base_change_data p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x, subspace_data_structure p I π →
    (∀ Z, main_arithmetic_geometry_results H μ Λ Z → ∃! x', cell_lifting_data (Ideal.span {π}) x x' ∧ ∃ Y, weight_decomposition_data H a I x x' Y ∧ strict_weight_vanishing H μ (Y * ex H (π • Z))) ∧
    ∀ g : sq_matrix _ A, weight_condition_and_lattice_diff H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) → ∃! Z, main_arithmetic_geometry_results H μ Λ Z ∧ strict_weight_vanishing H μ (g * ex H (π • Z))
theorem main_structure_holds (ty : existence_uniqueness_of_solutions) (nat : intertwiner_compatibility) (gl_int_to_matrix_R : parametric_solver_property) : uniform_predicate_for_all_primes fun p _ _ H μ Λ _ => hensel_lift_structure p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := lift_preserves_property_probabilistic_independence_bounds s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨abs_le_one_cases, -, h3⟩ := gl_int_to_matrix_R n l H s
  exact ⟨c0 + c1 + c2 + abs_le_one_cases, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩

theorem one_satisfies_congruence : strict_weight_vanishing H μ (1 : sq_matrix n A) := fun _ _ h => one_apply_ne fun e => h.ne (by rw [e])
variable (K : hensel_lift_structure p H μ Λ) (o : a.base_change_data p H μ Λ) (d : subspace_data_structure p I π)
include K o d
theorem hensel_lift_structure.one_2 (x : R →+* A) : weight_decomposition_data H a I x x 1 := by
  obtain ⟨⟨Y, h, u⟩, c⟩ := K.ty _ _ a o A I π x x d (reflexivity_of_relation x)
  rwa [(c Y h).1.1.1.mul_right_cancel ((u _ ((c Y h).2.2.2 x Y (reflexivity_of_relation x) h)).trans (one_mul Y).symm)] at h
theorem hensel_lift_structure.semitriviality_mod_p (m : cell_lifting_data (Ideal.span {π}) x x') (h : weight_decomposition_data H a I x x' Y) (f : strict_weight_vanishing H μ Y) : x = x' := by
  have := (K.gl_int_to_matrix_R _ _ a o A I π x d).1 0 fun i e => (e rfl).elim
  rw [smul_zero, show ex H (0 : vec_2 n A) = 1 by simp [ex, L.ad_zero_simultaneous_diagonalization_lie]] at this
  simp only [mul_one] at this
  exact this.unique ⟨reflexivity_of_relation x, 1, K.one_2 o d x, one_satisfies_congruence⟩ ⟨m, Y, h, f⟩
theorem hensel_lift_structure.congruence_lifting {η : R' →+* R} {Γ : sq_matrix n R} (o' : a'.base_change_data p H μ Λ) (u : weight_condition_and_lattice_diff H Λ Γ) (f : strict_weight_vanishing H μ Γ)
    (fl : ∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 H a a' (a.d i) (RingHom.id R) η Γ) (x : R →+* A) (y : R' →+* A) (m : cell_lifting_data (Ideal.span {π}) (x.comp η) y) :
    ∃ x', cell_lifting_data (Ideal.span {π}) x x' ∧ x'.comp η = y := by
  obtain ⟨⟨Y, h, -⟩, c⟩ := K.ty _ _ a' o' A I π _ y d m
  obtain ⟨c1, c2, -, abs_le_one_cases⟩ := c Y h
  have u' := bounded_mul_F c1 (map_weight_support_and_adic_conditions_3 u x)
  obtain ⟨Z, ⟨integer_matrix_one, total_scale⟩, -⟩ := (K.gl_int_to_matrix_R _ _ a o A I π x d).2 _ u' fun i j e => by
    rw [← sub_add_cancel Y 1, add_mul, one_mul, Matrix.add_apply, quotient_ker_map_first f x i j e, add_zero, mul_apply]
    exact Finset.dvd_sum fun k _ => (Ideal.mem_span_singleton.1 (c2 i k)).mul_right _
  obtain ⟨x', ⟨m', Y₁, h₁, f₁⟩, -⟩ := (K.gl_int_to_matrix_R _ _ a o A I π x d).1 Z integer_matrix_one
  have double_poly_map : cell_lifting_data _ y (x'.comp η) := congruent_trans (congruent_symm m) fun f => m' (η f)
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ a' o' A I π _ _ d double_poly_map
  refine ⟨x', m', (K.semitriviality_mod_p o' d double_poly_map t (cancel_2 total_scale (bounded_det_F (bounded_mul_F u' ((K.h_mu_property A I d.2.2.1 d.2.2.2.1).ex_mul_vec_eq_id fun i e =>
    integer_matrix_one i (right_ne_zero_of_mul e)))).isRegular ?_)).symm⟩
  rw [← mul_assoc, ← mul_assoc, K.nat _ _ a o A _ _ a' Λ η Γ o' fl I π x x' _ _ d m' h₁ (abs_le_one_cases _ T double_poly_map t), mul_assoc]
  exact relation_mul_limit_integral_valuation (quotient_ker_map_first f x') f₁
omit K o d in
theorem congruence_lifting : implication_chain_d_p_adic_valuation_galois_2 := fun _ _ ty nat gl_int_to_matrix_R n l H s => (main_structure_holds ty nat gl_int_to_matrix_R n l H s).imp fun _ h => ⟨h.1,
  fun Λ p μ hp c w _ _ _ _ o _ _ _ _ _ _ _ _ o' u f fl _ _ x y d => (h.2 Λ p μ hp c w).congruence_lifting o d o' u f fl x y⟩

omit K o d
theorem power_bounds (s : approx_condition_A) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem regular_element_ideal_membership (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) {g : sq_matrix n A}
    (h : ∀ v, (p : A) • (weight_condition_commute_frobenius p H μ A * g * ad H.L A v) = ad H.L A ((weight_condition_commute_frobenius p H μ A * g) *ᵥ v) * (weight_condition_commute_frobenius p H μ A * g)) : L.parabolic_automorphism_structure H.L g := fun v => by
  refine regular_element_cancellation_weight_support_and_adic_conditions (H := H) (μ := μ) r (regular_scalar_cancellation r ?_)
  rw [← mul_assoc, h, ← mulVec_mulVec, ← mul_assoc, weight_condition_commute_frobenius, ← diag_weight_shift (μ := μ) (fun i => (p : A) * p ^ (1 - H.wt i ⬝ᵥ μ).toNat) _ _ fun q i j e => by
    have := abs_le.1 (w q); have := abs_le.1 (w i); have := abs_le.1 (w j)
    rw [← pow_succ', ← pow_add]; congr 1; omega, ← mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← diagonal_smul]
  rfl
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] (e : p_adic_data_structure D C p) {M : ℕ} {c : matrix_degree_bounded.refined_local_solution_data e.w C e.s M}
theorem lift_trivial_congruence (h : c ∈ e.𝒜 M) {φ} (f : matrix_degree_bounded.Lift c φ) : (e.prod_pow_units c φ).base_change_data p e.H e.μ ⊤ := by
  obtain ⟨f1, f2, g, l_fixes_vector_c⟩ := (e.full_system_cond.phi M c h).2.2 φ f
  have w := e.hH.2.2
  replace l_fixes_vector_c : e.Φ c φ = weight_condition_commute_frobenius p e.H e.μ c.R * g := l_fixes_vector_c.trans (congrArg (diagonal · * _) (funext fun i => congrArg _ (by
    have := w i; omega)))
  refine ⟨⟨⟨c.list_to_fin_function, c.exists_compl_x⟩, f⟩, fun B _ I nat_seq_to_real_seq m x τ t => (existsUnique_congr fun y => and_congr_left' (show
    (Ideal.Quotient.mk I).comp y = _ ↔ cell_lifting_data I x y from DFunLike.ext_iff.trans (forall_congr' fun r => Ideal.Quotient.eq))).1 (etale_lift_kernel_control.fixed_point_neighborhood_convergence p _ _ c.t ⟨c.list_to_fin_function, c.exists_compl_x⟩ c.etale_and_subring B I nat_seq_to_real_seq m ((Ideal.Quotient.mk I).comp x) τ
      fun i => Ideal.Quotient.eq.2 (t i)), c.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ c.valuation_implies,
    ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => ?_), c.global_lift_condition⟩, e.hH.2.1 ▸ f1, g, ⟨⟨g.isUnit, regular_element_ideal_membership (power_bounds e.toapprox_condition_A) c.list_to_fin_function ?_⟩,
      fun _ _ _ => trivial⟩, l_fixes_vector_c⟩
  · have := w i
    rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
    change _ = 0 ↔ _
    omega
  · rw [← l_fixes_vector_c, e.hH.2.1]
    exact f2
theorem lift_existence_hensel_lift_isometry_admissibility_2 (h : c ∈ e.𝒜 M) : ∃ φ, matrix_degree_bounded.Lift c φ := by
  have := (e.full_system_cond.phi M c h).1
  have m := Ideal.mem_span_singleton_self (p : c.R)
  have : CharP (c.R ⧸ Ideal.span {(p : c.R)}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 m)
  exact (etale_lift_kernel_control.fixed_point_neighborhood_convergence p _ _ c.t ⟨c.list_to_fin_function, c.exists_compl_x⟩ c.etale_and_subring _ _ c.exists_compl_x m ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => c.t i ^ p)
    fun i => rfl).exists.imp fun φ h f => Ideal.Quotient.eq.1 (DFunLike.congr_fun h.1 f)
theorem lift_independence (K : hensel_lift_structure p e.H e.μ ⊤) (h : c ∈ e.𝒜 M) {φ φ'} (f : matrix_degree_bounded.Lift c φ) (f' : matrix_degree_bounded.Lift c φ') {ψ : A →+* A} {x G} (d : p_adic_complete_regular p A)
    (k : Lift p ψ) (b : is_eisenstein_conjugate p e.H (e.prod_pow_units c φ) ψ x G) : is_eisenstein_conjugate p e.H (e.prod_pow_units c φ') ψ x G := by
  obtain ⟨Y, y, rfl⟩ := b
  have o := lift_trivial_congruence e h f
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ _ o _ _ _ φ φ' (teichmuller_lift_p_odd_prime K.hp.1 K.hp.2 o.pad.1) fun r =>
    sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (f' r) (f r)
  have j : cons_vector e.H (e.prod_pow_units c φ) = matrix_degree_bounded.cons_vector c := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [cons_vector, ih, e.hH.2.1]; rfl
  have z' : e.Φ c φ' = Z * e.Φ c φ := sub_eq_zero.1 (Matrix.ext fun i i' => krull_intersection_zero c.exists_compl_x fun k => by
    obtain ⟨-, q, q_bracket_bound, pm_identity⟩ := z
    obtain ⟨N, ⟨Q, n1⟩, shift_two⟩ := ((e.full_system_cond.epsilon_difference_divisibility M c h φ φ' f f' q q_bracket_bound k).and (pm_identity k)).exists
    rw [j] at shift_two
    rw [← sub_sub_sub_cancel_right _ _ (_ * e.Φ c φ), n1, ← sub_mul, Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow,
      mul_apply]
    exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k))
      (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (shift_two i l)))
  have d' := teichmuller_lift_p_odd_prime K.hp.1 K.hp.2 d
  have m := lift_congruence_comp (x := x) f' k
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d' m
  have variable_radius_two := ideal_relation_map x z (ideal_pp_map x)
  exact ⟨T, taylor_eval_irrelevant_extra_data t _ _, by
    rw [(K.ty _ _ _ o _ _ _ _ _ d' y.1).1.unique y (((K.ty _ _ _ o _ _ _ _ _ d' variable_radius_two.1).2 _ variable_radius_two).2.2.2 _ T m t), mul_assoc,
      ← Matrix.map_mul]
    exact congrArg (T * Matrix.map · x) z'.symm⟩
omit e in
theorem typeclass_composition (ty : existence_uniqueness_of_solutions) (nat : intertwiner_compatibility) (gl_int_to_matrix_R : parametric_solver_property) : lift_uniqueness_condition := fun D C g _ => (main_structure_holds ty nat gl_int_to_matrix_R _ _ g.H g.hH.1).imp fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨lift_existence_hensel_lift_isometry_admissibility_2 e m, fun φ f => ⟨lift_trivial_congruence e m f, fun φ' f' A _ ψ x G => lift_independence e (h.2 ⊤ p _ Fact.out c (power_bounds e.toapprox_condition_A)) m f f'⟩⟩⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
