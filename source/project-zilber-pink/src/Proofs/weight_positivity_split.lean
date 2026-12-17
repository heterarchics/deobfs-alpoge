import Proofs.graded_hopf_algebra_2
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R] {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : sq_matrix n R}

variable (H Λ) in
def PerfectoidData (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ν ≠ 0
theorem PerfectoidData.neg_2 (h : PerfectoidData H Λ ν) : PerfectoidData H Λ (-ν) := fun i a b => by rw [dotProduct_neg]; exact neg_ne_zero.2 (h i a b)
theorem nonneg_nonzero_dot_one_positive {v : Fin l → ℤ} (h : 0 ≤ v) (h0 : v ≠ 0) : 0 < v ⬝ᵥ 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
  exact Finset.sum_pos' (fun k _ => by simpa using h k) ⟨k, Finset.mem_univ _, by simpa using lt_of_le_of_ne (h k) (Ne.symm hk)⟩
theorem all_ones_satisfies_weight_condition (σ : Std H) : PerfectoidData H Λ 1 := fun i a _ => (σ.base.2 i).elim (fun h => (nonneg_nonzero_dot_one_positive h a).ne') fun h e => by
  have := nonneg_nonzero_dot_one_positive (neg_nonneg.2 h) (neg_ne_zero.2 a)
  rw [neg_dotProduct, e] at this; omega
variable (H Λ) in
structure weight_split_data (i : Fin n) (ν w_measure ν' : Fin l → ℤ) : Prop where
  mem : H.wt i ∈ Λ
  pos : 0 < H.wt i ⬝ᵥ ν
  zero : H.wt i ⬝ᵥ w_measure = 0
  neg : H.wt i ⬝ᵥ ν' < 0
  h_weight_split_bound : ∀ a, a ≠ i → H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → 0 < H.wt a ⬝ᵥ w_measure ∧ 0 < H.wt a ⬝ᵥ ν'
theorem approximate_function (σ : Std H) (hν : PerfectoidData H Λ ν) (h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0) :
    ∃ i w_measure ν', H.wt i ⬝ᵥ μ < 0 ∧ weight_split_data H Λ i ν w_measure ν' := by
  obtain ⟨i, hi, basis_product⟩ := Set.exists_min_image {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0} (fun i => H.wt i ⬝ᵥ ν) (Set.toFinite _) h
  obtain ⟨h1, h2, h3⟩ := hi
  obtain ⟨j, e⟩ := weight_inverse_exists σ i
  obtain ⟨_, ρ, c⟩ := σ.matrix_block_embedding (wt_dot_nu_ne_zero_implies_wt_ne_zero h2.ne') e
  refine ⟨i, (2 : ℤ) • ν - (H.wt i ⬝ᵥ ν) • ρ, (4 : ℤ) • ν - (2 * (H.wt i ⬝ᵥ ν) + 1) • ρ, h3, h1, h2, ?_, ?_, fun a a1 a2 a3 => ?_⟩ <;>
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  · rw [c.two]; omega
  · rw [c.two]; omega
  have k_leq_R_bound := (c.extract_witness_from_existential_bounded_field_degree_framework a).2
  by_cases k : 0 < H.wt a ⬝ᵥ ρ
  · obtain ⟨b, hb⟩ := teichmuller_downward c k
    have e1 := H.to_onnf_abbrev _ _ _ hb
    have index_three : H.wt b ≠ 0 := fun z => a1 (H.one _ _ (by rw [e1, z, add_zero]) (wt_dot_nu_ne_zero_implies_wt_ne_zero a3.ne'))
    have bound_iterated : H.wt b ∈ Λ := by simpa [e1] using sub_mem a2 h1
    obtain ⟨b', e'⟩ := weight_inverse_exists σ b
    have e2 : ∀ s, H.wt a ⬝ᵥ s = H.wt i ⬝ᵥ s + H.wt b ⬝ᵥ s := fun s => by rw [e1, add_dotProduct]
    have q_bracket_bound := hν b index_three bound_iterated
    have pm_identity := e2 ν
    have ev_negation_identity := e2 μ
    have four_arg_typed_product := weight_dot_product_negation e' ν
    have field_extension_rational_function_closure := weight_dot_product_negation e' μ
    have pointwise_has_witness : 0 < H.wt b ⬝ᵥ ν := by
      by_contra f
      by_cases f' : H.wt a ⬝ᵥ μ < 0
      · have : H.wt i ⬝ᵥ ν ≤ H.wt a ⬝ᵥ ν := basis_product a ⟨a2, a3, f'⟩
        omega
      · have : H.wt i ⬝ᵥ ν ≤ H.wt b' ⬝ᵥ ν := basis_product b' ⟨wt_sum_zero_mem_of_mem e' bound_iterated, by omega, by omega⟩
        omega
    have := mul_nonneg h2.le (sub_nonneg.2 k_leq_R_bound)
    constructor <;> nlinarith
  · have := mul_nonneg h2.le (neg_nonneg.2 (not_lt.1 k))
    constructor <;> nlinarith
theorem weight_split_data.weight_split_cross_positive {w_measure ν'} (d : weight_split_data H Λ i ν w_measure ν') (σ : Std H) (hν : PerfectoidData H Λ ν) {a} (h : H.wt a ∈ Λ) (p : 0 < H.wt a ⬝ᵥ w_measure) :
    a ≠ i ∧ 0 < H.wt a ⬝ᵥ ν := by
  obtain ⟨b, e⟩ := weight_inverse_exists σ a
  have q0 := hν a (wt_dot_nu_ne_zero_implies_wt_ne_zero p.ne') h
  have q_bracket_bound := weight_dot_product_negation e w_measure
  have pm_identity := d.h_weight_split_bound b (fun f => by rw [f, d.zero] at q_bracket_bound; omega) (wt_sum_zero_mem_of_mem e h)
  rw [weight_dot_product_negation e, q_bracket_bound] at pm_identity
  exact ⟨fun f => by rw [f, d.zero] at p; omega, by omega⟩
theorem weight_induction_on_cone (σ : Std H) (hμ : PerfectoidData H Λ μ) {P : (Fin l → ℤ) → Prop}
    (st : ∀ i ν w_measure ν', PerfectoidData H Λ ν → PerfectoidData H Λ ν' → H.wt i ⬝ᵥ μ < 0 → weight_split_data H Λ i ν w_measure ν' → P ν' → P ν)
    (b : ∀ ν, (∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 < H.wt i ⬝ᵥ μ) → P ν) (hν : PerfectoidData H Λ ν) : P ν := by
  obtain ⟨N, hN⟩ : ∃ N, {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0}.ncard < N := ⟨_, Nat.lt_succ_self _⟩
  induction N generalizing ν with
  | zero => omega
  | succ N ih =>
    by_cases h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0
    · obtain ⟨i, w_measure, ν', h3, d⟩ := approximate_function σ hν h
      have matrix_right_inverse : ∀ a, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (H.wt a ⬝ᵥ ν' < 0 → H.wt a ⬝ᵥ μ < 0) := fun a b c => by
        by_cases f : a = i
        · rw [f]; exact ⟨d.neg.ne, fun _ => h3⟩
        · have := d.h_weight_split_bound a f b c; omega
      have matrix_left_inverse : ∀ a, H.wt a ≠ 0 → H.wt a ∈ Λ → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (0 < H.wt a ⬝ᵥ ν' → H.wt a ⬝ᵥ μ < 0 → 0 < H.wt a ⬝ᵥ ν) := fun a b c => by
        obtain ⟨a', e'⟩ := weight_inverse_exists σ a
        have q0 := hν a b c
        have q_bracket_bound := matrix_right_inverse a c
        have pm_identity := matrix_right_inverse a' (wt_sum_zero_mem_of_mem e' c)
        rw [weight_dot_product_negation e', weight_dot_product_negation e', weight_dot_product_negation e'] at pm_identity
        omega
      have r : PerfectoidData H Λ ν' := fun a b c => (matrix_left_inverse a b c).1
      refine st i ν w_measure ν' hν r h3 d (ih r (lt_of_lt_of_le (Set.ncard_lt_ncard ?_ (Set.toFinite _)) (Nat.le_of_lt_succ hN)))
      exact ⟨fun a c => ⟨c.1, (matrix_left_inverse a (wt_dot_nu_ne_zero_implies_wt_ne_zero c.2.1.ne') c.1).2 c.2.1 c.2.2, c.2.2⟩, fun c => d.neg.not_gt (c ⟨d.mem, d.pos, h3⟩).2.1⟩
    · exact b ν fun i a c => lt_of_le_of_ne (not_lt.1 fun e => h ⟨i, a, c, e⟩) (hμ i (wt_dot_nu_ne_zero_implies_wt_ne_zero c.ne') a).symm
theorem cone_closed_under_addition_root_group_frobenius (Λ : lie_algebra_basis_structure l) : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem graded_piece_characterization (γ : hypothesis_structure_nonzero_weights H R) : g ∈ p_adic_field_data H Λ ⊤ ν ↔ parabolic_automorphism_structure H.L g ∧ g - 1 ∈ approx_condition_A H R (tower_10_pow_100 Λ ν 0) :=
  ⟨fun h => (γ.augmentation_equals_unipotent (cone_closed_under_addition_root_group_frobenius Λ)).ge h, fun h => (γ.augmentation_equals_unipotent (cone_closed_under_addition_root_group_frobenius Λ)).le h⟩
theorem filtration_element_in_submonoid {S : Submonoid (sq_matrix n R)} {s : List (Fin n)} {a : vec_2 n R} (h : ∀ i ∈ s, x H i (a i) ∈ S) : F H s a ∈ S :=
  list_prod_mem fun _ b => by obtain ⟨i, c, rfl⟩ := List.mem_map.1 b; exact h i c
theorem split (γ : hypothesis_structure_nonzero_weights H R) (h1 : H.wt i ∈ Λ) (h2 : 0 < H.wt i ⬝ᵥ ν) (hg : g ∈ p_adic_field_data H Λ ⊤ ν) :
    ∃ u ∈ U H ⊤ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν ∧ v ≠ H.wt i}, ∃ a, g = u * x H i a := by
  classical
  obtain ⟨s, nd, hs⟩ : ∃ s : List (Fin n), s.Nodup ∧ ∀ a, a ∈ s ↔ a ≠ i ∧ H.wt a ∈ tower_10_pow_100 Λ ν 0 :=
    ⟨((Finset.univ.filter fun a => H.wt a ∈ tower_10_pow_100 Λ ν 0).erase i).toList, Finset.nodup_toList _, by simp⟩
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.mem_open_map_mul (cone_closed_under_addition_root_group_frobenius Λ) (s := s.concat i) (List.Nodup.concat (fun b => ((hs i).1 b).1 rfl) nd) (fun a => by
    rw [List.concat_eq_append, List.mem_append, List.mem_singleton, hs]
    by_cases f : a = i
    · exact iff_of_true (Or.inr f) (f ▸ ⟨h1, h2⟩)
    · simp [f]) ((graded_piece_characterization γ).1 hg)
  refine ⟨F H s a, filtration_element_in_submonoid fun b c => ?_, a i, by simp [F]⟩
  obtain ⟨c1, c2⟩ := (hs b).1 c
  exact root_elem_in_unipotent (filtration_element_nonzero_algebraic_group_decomposition c2) ⟨c2.1, c2.2, fun f => c1 (H.one _ _ f (filtration_element_nonzero_algebraic_group_decomposition c2))⟩ trivial
section
variable (γ : hypothesis_structure_nonzero_weights H R) (σ : Std H) {Z : Set (sq_matrix n R)}
  (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (hμ : PerfectoidData H Λ μ)
include γ σ one_point_weighted_sum_probabilistic_independence_bounds hμ
theorem grid_point (hν : PerfectoidData H Λ ν) (hg : g ∈ p_adic_field_data H Λ ⊤ ν) {z} (hz : z ∈ Z) : ∃ u ∈ p_adic_field_data H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z' := by
  refine weight_induction_on_cone σ hμ (P := fun ν => ∀ g ∈ p_adic_field_data H Λ ⊤ ν, ∀ z ∈ Z, ∃ u ∈ p_adic_field_data H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z')
    (fun i ν w_measure ν' _ _ _ d ih g hg z hz => ?_) (fun ν h g hg z hz => ⟨g, unipotent_in_positive_group hg fun i _ b => ⟨b.1, h i b.1 b.2⟩, z, hz, rfl⟩) hν g hg z hz
  obtain ⟨j, e⟩ := weight_inverse_exists σ i
  obtain ⟨v, boolean_component_weight, a, rfl⟩ := split γ d.mem d.pos hg
  obtain ⟨b, z', hz', e1⟩ := one_point_weighted_sum_probabilistic_independence_bounds i j (wt_dot_nu_ne_zero_implies_wt_ne_zero d.pos.ne') d.mem e a z hz
  rw [mul_assoc, e1, ← mul_assoc]
  exact ih _ (mul_mem (unipotent_in_positive_group boolean_component_weight fun a _ c => ⟨c.1, (d.h_weight_split_bound a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).2⟩)
    (x_mem_G_prime (wt_sum_zero_mem_of_mem e d.mem) (by have := d.neg; rw [weight_dot_product_negation e]; omega) trivial)) z' hz'
theorem diophantine_union (h1 : 1 ∈ Z) (hT : ∀ u, ∀ z ∈ Z, diagonal_torus_element_root_group_frobenius H u * z ∈ Z) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ p_adic_field_data H Λ ⊤ μ, ∃ z ∈ Z, g = u * z := by
  have := induction_on_G (P := fun g => ∀ u ∈ p_adic_field_data H Λ ⊤ μ, ∀ z ∈ Z, ∃ u' ∈ p_adic_field_data H Λ ⊤ μ, ∃ z' ∈ Z, g * (u * z) = u' * z')
    (fun t _ u a z b => ?_) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) hg 1 (one_mem _) 1 h1
  · simpa using this
  · obtain ⟨y, one_le_y_x, y2⟩ := T_conjugates_U (diagonal_in_full_torus t) a
    exact ⟨y, one_le_y_x, _, hT t z b, by rw [← mul_assoc, y2, mul_assoc]⟩
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (x_mem_G_prime b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, integer_matrix_one, p2, two_pow_le_ack_three⟩ := grid_point γ σ one_point_weighted_sum_probabilistic_independence_bounds hμ.neg_2 hμ d f
    rw [two_pow_le_ack_three, ← mul_assoc]
    exact grid_point γ σ one_point_weighted_sum_probabilistic_independence_bounds hμ hμ.neg_2 (mul_mem (x_mem_G_prime b (by have := hμ i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, integer_matrix_one, p2, two_pow_le_ack_three⟩ := pb u d z f
    rw [mul_assoc, two_pow_le_ack_three]
    exact pa u1 p1 integer_matrix_one p2
end

abbrev integer_vector_equiv (l : ℕ) := (Fin l → ℤ) ≃+ (Fin l → ℤ)
variable (H) in
def spanning_communicator_condition (w : integer_vector_equiv l) (g : sq_matrix n R) : Prop := ∀ a b, H.wt a ≠ w (H.wt b) → g a b = 0
variable (H R) in
def good_pair_structure_good_pair_approximation (v : Fin l → ℤ) : sq_matrix n R := diagonal fun a => if H.wt a = v then 1 else 0
variable {w w' : integer_vector_equiv l}
theorem spanning_communicator_condition.linear_map_lift (h : spanning_communicator_condition H w g) (v) : good_pair_structure_good_pair_approximation H R (w v) * g = g * good_pair_structure_good_pair_approximation H R v := Matrix.ext fun a b => by
  rw [good_pair_structure_good_pair_approximation, good_pair_structure_good_pair_approximation, diagonal_mul, mul_diagonal]
  by_cases f : H.wt a = w (H.wt b)
  · simp [f]
  · simp [h a b f]
theorem spanning_communicator_condition.action_preserves_membership (h : spanning_communicator_condition H w g) (e : g * g' = 1) : spanning_communicator_condition H w.symm g' := fun a b f => by
  have : g' * good_pair_structure_good_pair_approximation H R (w (H.wt a)) = good_pair_structure_good_pair_approximation H R (H.wt a) * g' := by
    rw [← mul_one (g' * _), ← e, mul_assoc, ← mul_assoc _ g, h.linear_map_lift, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have := congrFun (congrFun this a) b
  rw [good_pair_structure_good_pair_approximation, good_pair_structure_good_pair_approximation, diagonal_mul, mul_diagonal, if_pos rfl, one_mul, if_neg fun z => f (by rw [z, w.symm_apply_apply]), mul_zero] at this
  exact this.symm
theorem spanning_communicator_condition.mul (h : spanning_communicator_condition H w g) (h' : spanning_communicator_condition H w' g') : spanning_communicator_condition H (w'.trans w) (g * g') := fun a b f =>
  Matrix.mul_apply.trans (Finset.sum_eq_zero fun s _ => by
    by_cases k : H.wt s = w' (H.wt b)
    · rw [h a s (by rwa [k]), zero_mul]
    · rw [h' s b k, mul_zero])
theorem zero_weight_shifted_refl (h : g ∈ approx_condition_A H R {0}) : spanning_communicator_condition H (.refl _) g := fun a b f => h a b (sub_ne_zero.2 f)
theorem torus_weight_shifted_refl (h : g ∈ T H A) : spanning_communicator_condition H (.refl _) g := by
  obtain ⟨u, -, rfl⟩ := mem_torus_iff_diagonal.1 h
  exact zero_weight_shifted_refl (diagonal_mem (Set.mem_singleton _) _)
theorem spanning_communicator_condition.coprimality_of_Z_up (h : spanning_communicator_condition H w g) (h' : spanning_communicator_condition H w.symm g') : g' * g ∈ approx_condition_A H R {0} := fun a b f =>
  h'.mul h a b fun z => f (by simpa [sub_eq_zero] using z)
theorem matrix_eq_entrywise (h : g = g') (a b) : g a b = g' a b := by rw [h]
theorem invertible_matrix_nonzero_column [Nontrivial R] (e : g * g' = 1) (j) : ∃ i, g i j ≠ 0 := by
  by_contra! f
  simpa [Matrix.mul_apply, f] using matrix_eq_entrywise (mul_eq_one_comm.1 e) j j
theorem spanning_communicator_condition.vec_single_of_vanishing (h : spanning_communicator_condition H w g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a) (f : a ≠ i) : g a j = 0 :=
  h a j fun z => f (H.one _ _ (z.trans e.symm) (z ▸ (map_ne_zero_iff w w.injective).2 hj))
theorem spanning_communicator_condition.conj (h : spanning_communicator_condition H w g) (hm : parabolic_automorphism_structure H.L g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a : R) :
    g * x H j a = x H i (g i j * a) * g := ad_commutation_implies_root_vector_relation (by rw [hm, differential_order.vec_single_of_vanishing (h.vec_single_of_vanishing hj e), ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc]) a
theorem spanning_communicator_condition.ex [Nontrivial R] (h : spanning_communicator_condition H w g) (γ : hypothesis_structure_nonzero_weights H R) (hg : g ∈ G H Λ A) (j) : ∃ i, H.wt i = w (H.wt j) ∧ H.wt i - H.wt j ∈ Λ := by
  obtain ⟨g', -, e⟩ := G_has_inverses γ hg
  obtain ⟨i, hi⟩ := invertible_matrix_nonzero_column e j
  exact ⟨i, by_contra fun f => hi (h i j f), by_contra fun f => hi (G_subset hg i j f)⟩
def zeta_norm_bounds (v ν : Fin l → ℤ) (h : v ⬝ᵥ ν = 2) : integer_vector_equiv l := AddEquiv.mk' (Function.Involutive.toPerm (fun s => s - (s ⬝ᵥ ν) • v) fun s => by
    simp only [sub_dotProduct, smul_dotProduct, h, smul_eq_mul]; module) fun s t => by
  show s + t - ((s + t) ⬝ᵥ ν) • v = s - (s ⬝ᵥ ν) • v + (t - (t ⬝ᵥ ν) • v)
  rw [add_dotProduct]; module
theorem reflection_apply_x {v : Fin l → ℤ} (h : v ⬝ᵥ ν = 2) (s) : zeta_norm_bounds v ν h s = s - (s ⬝ᵥ ν) • v := rfl
theorem ad_double_root_element (c : weight_pair_condition H i j m ν) (two : IsUnit (2 : R)) {p : R} (hp : 2 * p = m) :
    ad H.L R (ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1) = diagonal fun a => ((H.wt a ⬝ᵥ ν : ℤ) : R) * p := by
  rw [ad_antisymmetry_lie_algebra_adjoint_properties, ad_single_basis_image, ad_single_basis_image]
  ext s t
  have := congrArg (Int.cast : ℤ → R) (congrFun (congrFun c.commutator_x s) t)
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, smul_eq_mul,
    diagonal_apply] at this
  refine two.mul_left_cancel ?_
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply]
  simp only [map_apply]
  push_cast at this
  rw [this, ← hp]
  split_ifs <;> ring
theorem small (γ : hypothesis_structure_nonzero_weights H R) {k : ℤ} (h0 : k ≠ 0) (h1 : -4 ≤ k) (h2 : k ≤ 4) : IsUnit (k : R) := by
  have : IsUnit ((12 : ℤ) : R) := by
    convert (γ.two.mul γ.two).mul γ.three using 1; norm_num
  refine isUnit_of_dvd_unit (Int.cast_dvd_cast _ _ ?_) this
  interval_cases k <;> first | exact (h0 rfl).elim | norm_num
theorem quadratic_form_identity_root_group_frobenius (γ : hypothesis_structure_nonzero_weights H R) (c : weight_pair_condition H i j m ν) {p a b : R} (hp : 2 * p = m) (e : p * a * b = -1) :
    spanning_communicator_condition H (zeta_norm_bounds _ ν c.two) (x H i a * x H j b * x H i a) := by
  have hi : H.wt i ≠ 0 := wt_dot_nu_ne_zero_implies_wt_ne_zero (by rw [c.two]; omega)
  have hj := wt_sum_zero_ne_zero c.weight_inverse_exists hi
  have delta_eq_difference := weight_dot_product_negation c.weight_inverse_exists ν
  have m1 := AddSubgroup.mem_zmultiples (H.wt i)
  have hg : x H i a * x H j b * x H i a ∈ G H (.zmultiples (H.wt i)) ⊤ :=
    mul_mem (mul_mem (root_elem_in_group_G hi m1 trivial) (root_elem_in_group_G hj (wt_sum_zero_mem_of_mem c.weight_inverse_exists m1) trivial)) (root_elem_in_group_G hi m1 trivial)
  have D := ad_double_root_element c γ.two hp
  have hh := Ring.mul_inverse_cancel _ γ.two
  have q : ∀ s, ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : R) * p) • (Pi.single s 1 : vec_2 n R)) := fun s => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, D, diagonal_mul_single_eq_smul]
  have q_bracket_bound := q i
  have pm_identity := q j
  have ev_negation_identity := ad_antisymmetric_simultaneous_diagonalization_lie (L := H.L) (R := R) (Pi.single j 1) (Pi.single i 1)
  rw [delta_eq_difference] at pm_identity
  rw [c.two] at q_bracket_bound pm_identity
  obtain ⟨h, paired_weight_bracket_h_e_o⟩ : ∃ h, ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = h := ⟨_, rfl⟩
  rw [paired_weight_bracket_h_e_o] at q_bracket_bound pm_identity ev_negation_identity D
  have a2_2 : ∀ s (a : R) v, x H s a *ᵥ v = v + a • ad H.L R (Pi.single s 1) *ᵥ v + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single s 1) *ᵥ v := fun s a v => by
    rw [x, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, pow_two (ad H.L R (Pi.single s 1)), mulVec_mulVec]
  have height_zero_real : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [a2_2, ad_single_mul_single_eq_zero]; simp
  have r1 : x H i a *ᵥ h = h - (2 * p * a) • (Pi.single i 1 : vec_2 n R) := by
    rw [a2_2, q_bracket_bound, mulVec_neg, mulVec_smul, ad_single_mul_single_eq_zero]; push_cast; module
  have r2 : x H j b *ᵥ h = h + (2 * p * b) • (Pi.single j 1 : vec_2 n R) := by
    rw [a2_2, pm_identity, mulVec_neg, mulVec_smul, ad_single_mul_single_eq_zero]; push_cast; module
  have minimum_exponential_sum_implies_zero_derivative : x H j b *ᵥ (h - (2 * p * a) • (Pi.single i 1 : vec_2 n R)) = -h - (2 * p * a) • (Pi.single i 1 : vec_2 n R) := by
    rw [mulVec_sub, mulVec_smul, r2, a2_2, ev_negation_identity, mulVec_neg, pm_identity]
    push_cast
    match_scalars <;> first | ring1 | linear_combination 2 * e | linear_combination (2 * p * b) * e + (2 * p ^ 2 * a * b ^ 2) * hh
  have fin24_to_fin4_integer_table := group_elements_satisfy_homogeneous_degree_bound γ hg h
  rw [← mulVec_mulVec, ← mulVec_mulVec, r1, minimum_exponential_sum_implies_zero_derivative, mulVec_sub, mulVec_neg, r1, mulVec_smul, height_zero_real, neg_sub, sub_sub_cancel_left, ad_negation_simultaneous_diagonalization_lie, D] at fin24_to_fin4_integer_table
  intro s t f
  by_contra z
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (by_contra fun y => z (G_subset hg s t y) : H.wt s - H.wt t ∈ AddSubgroup.zmultiples (H.wt i))
  have matrix_right_inverse := congrArg (· ⬝ᵥ ν) hk
  simp only [smul_dotProduct, sub_dotProduct, c.two, smul_eq_mul] at matrix_right_inverse
  have bound_iterated := c.extract_witness_from_existential_bounded_field_degree_framework s
  have k_leq_R_bound := c.extract_witness_from_existential_bounded_field_degree_framework t
  have etale_lifting_2 := congrFun (congrFun fin24_to_fin4_integer_table s) t
  rw [neg_mul, Matrix.neg_apply, mul_diagonal, diagonal_mul] at etale_lifting_2
  refine z (((small γ (k := H.wt s ⬝ᵥ ν + H.wt t ⬝ᵥ ν) (fun y => f ?_) (by omega) (by omega)).mul
    (IsUnit.of_mul_eq_one (a := p) (-(a * b)) (by linear_combination -e))).mul_right_eq_zero.1 ?_)
  · rw [reflection_apply_x, show H.wt t ⬝ᵥ ν = -k by omega, neg_smul, hk]; abel
  · push_cast; linear_combination etale_lifting_2

end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
