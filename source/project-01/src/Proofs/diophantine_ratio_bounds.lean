import Mathlib
import Proofs.variety_coordinate_decomposition
import Proofs.mobius_upper_half_plane_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.E.cardinality_bounds_and_index_symmetry

open abc_analytic_foundation

noncomputable section

theorem matrix_diophantine_condition {g : Matrix (Fin 2) (Fin 2) ℤ} {N : ℕ} (hg : abc_analytic_foundation.J.is_primitive_matrix g)
    (hd : g.det = (N : ℤ)) (h2 : 2 ≤ N) : abc_analytic_foundation.H.is_nonscalar_matrix g := by
  rintro ⟨m, rfl⟩
  have hu : IsUnit m := hg m (fun a b => by
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp)
  have det_bound_divisibility : (Matrix.scalar (Fin 2) m).det = m * m := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [det_bound_divisibility] at hd
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> omega

theorem membership_in_opaque_set_from_ratio (left_kernel_of_one_minus_eps : abc_analytic_foundation.J.matrix_existence_from_relation) {n : ℕ} (P : analytic_data_structure n) (i k i' k' : Fin n) (X : ℝ) {u : ℂ}
    (hu : u ∈ R) {N N' : ℕ} (hN : (N : ℝ) ≤ X) (hN' : (N' : ℝ) ≤ X)
    (hr : root_coefficient_relations N (componentwise_lift (P.β u)) i k) (hr' : root_coefficient_relations N' (componentwise_lift (P.β u)) i' k') :
    u ∈ abc_analytic_foundation.H.restricted_determinant_set P i k i' k' X := by
  have hc : ∀ m, P.β u m ∈ upper_half_plane_abc_analytic_foundation := fun m => abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P (R_subset hu) m
  obtain ⟨g, hg, hgd, hgm⟩ := left_kernel_of_one_minus_eps N _ _ (hc i) (hc k) hr.1
  obtain ⟨g', hg', kernel_dist_bound, h_kernel_membership⟩ := left_kernel_of_one_minus_eps N' _ _ (hc i') (hc k') hr'.1
  refine ⟨hu, g, g', ?_, ?_, hgm, h_kernel_membership, fun h => matrix_diophantine_condition hg hgd (hr.2 h),
    fun h => matrix_diophantine_condition hg' kernel_dist_bound (hr'.2 h)⟩
  · rw [hgd]; push_cast; exact hN
  · rw [kernel_dist_bound]; push_cast; exact hN'

theorem set_symmetry_in_indices {n : ℕ} (C : step_function_structure_matrix_step_filtration_foundations n) (i k i' k' : Fin n) (X : ℝ) :
    bounded_coordinate_condition_set C i k i' k' X = bounded_coordinate_condition_set C i' k' i k X := by
  ext x
  constructor
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩

theorem finset_set_symmetry_in_indices {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) :
    abc_analytic_foundation.H.analytic_log_bound S i k i' k' = abc_analytic_foundation.H.analytic_log_bound S i' k' i k := by
  unfold abc_analytic_foundation.H.analytic_log_bound
  congr 1
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem cardinality_bound_by_power (lam_pow_bound : abc_analytic_foundation.P.almost_finite_zeros) (left_kernel_of_one_minus_eps : abc_analytic_foundation.J.matrix_existence_from_relation) (h_h_ge_eight : abc_analytic_foundation.H.galois_module_rank_bound) {n : ℕ} (C : step_function_structure_matrix_step_filtration_foundations n)
    (i k i' k' v1 v2 : Fin n)
    (h_ae_linear : ∀ P : analytic_data_structure n, Over P C → Indep P (abc_analytic_foundation.H.analytic_log_bound C.S i k i' k'))
    (h_val_condition : v1 ∈ C.S) (hv1 : v1 = i ∨ v1 = k) (h_global_pres_2 : v1 ≠ i') (h_bound_3_2 : v1 ≠ k')
    (h_bound_51 : v2 ∈ C.S) (global_presentation_existence_conjecture_trivial : v2 = i' ∨ v2 = k') (ε : ℝ) (hε : 0 < ε) :
    ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (bounded_coordinate_condition_set C i k i' k' X).Finite ∧ ((bounded_coordinate_condition_set C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε := by
  classical
  obtain ⟨B, h_b_finite, h_bound_y, kernel_vanishes_on_range_complement, hV0, hcov⟩ := lam_pow_bound n C ⟨v1, h_val_condition⟩
  have hH : ∀ β ∈ B, ∃ Cb : ℝ, ∀ X : ℝ, 1 ≤ X →
      (abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X).Finite ∧
        ((abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X).ncard : ℝ) ≤ Cb * X ^ ε := fun β hβ =>
    h_h_ge_eight n β C.S i k i' k' v1 v2 (fun k₀ hk₀ => ((h_bound_y β hβ).2.1 k₀ hk₀).2)
      (h_ae_linear β (h_bound_y β hβ)) h_val_condition hv1 h_global_pres_2 h_bound_3_2 h_bound_51 global_presentation_existence_conjecture_trivial ε hε
  choose! Cb range_bdd_above using hH
  set s : Finset (analytic_data_structure n) := h_b_finite.toFinset with hs
  refine ⟨(kernel_vanishes_on_range_complement.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0, fun X hX => ?_⟩
  set W : Set (Fin n → ℂ) :=
    kernel_vanishes_on_range_complement ∪ ⋃ β ∈ s, (fun u => componentwise_lift (β.β u)) '' abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X with hW
  have hsub : bounded_coordinate_condition_set C i k i' k' X ⊆ W := by
    rintro x ⟨hxV, N, N', hN, hN', hr, hr'⟩
    rcases hcov hxV with hx0 | hx
    · exact Or.inl hx0
    · right
      simp only [Set.mem_iUnion] at hx
      obtain ⟨β, hβ, z, ⟨u, hu, rfl⟩, rfl⟩ := hx
      exact Set.mem_biUnion (h_b_finite.mem_toFinset.2 hβ) ⟨u, membership_in_opaque_set_from_ratio left_kernel_of_one_minus_eps β i k i' k' X hu hN hN' hr hr', rfl⟩
  have h_finite_image : ∀ β ∈ s, ((fun u => componentwise_lift (β.β u)) '' abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X).Finite :=
    fun β hβ => ((range_bdd_above β (h_b_finite.mem_toFinset.1 hβ) X hX).1).image _
  have h_finite_union_2 : (⋃ β ∈ s, (fun u => componentwise_lift (β.β u)) '' abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X).Finite :=
    Set.Finite.biUnion s.finite_toSet fun β hβ => h_finite_image β hβ
  have h_finite_subset : W.Finite := hV0.union h_finite_union_2
  refine ⟨h_finite_subset.subset hsub, ?_⟩
  have h1 : (bounded_coordinate_condition_set C i k i' k' X).ncard ≤ W.ncard := Set.ncard_le_ncard hsub h_finite_subset
  have h2 : W.ncard ≤ kernel_vanishes_on_range_complement.ncard +
      (⋃ β ∈ s, (fun u => componentwise_lift (β.β u)) '' abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X).ncard :=
    Set.ncard_union_le _ _
  have h3 := Finset.set_ncard_biUnion_le s
    (fun β => (fun u => componentwise_lift (β.β u)) '' abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X)
  have h4 : ∀ β ∈ s, (((fun u => componentwise_lift (β.β u)) '' abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X).ncard : ℝ) ≤
      max (Cb β) 0 * X ^ ε := by
    intro β hβ
    have hb := range_bdd_above β (h_b_finite.mem_toFinset.1 hβ) X hX
    have hi : ((fun u => componentwise_lift (β.β u)) '' abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X).ncard ≤
        (abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X).ncard := Set.ncard_image_le hb.1
    have hXe : 0 ≤ X ^ ε := Real.rpow_nonneg (by linarith) ε
    calc (((fun u => componentwise_lift (β.β u)) '' abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X).ncard : ℝ)
        ≤ (abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X).ncard := by exact_mod_cast hi
      _ ≤ Cb β * X ^ ε := hb.2
      _ ≤ max (Cb β) 0 * X ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hXe
  have hX1 : (1 : ℝ) ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h5 : ((bounded_coordinate_condition_set C i k i' k' X).ncard : ℝ) ≤ (kernel_vanishes_on_range_complement.ncard : ℝ) +
      ∑ β ∈ s, (((fun u => componentwise_lift (β.β u)) '' abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X).ncard : ℝ) := by
    have := h1.trans (h2.trans (Nat.add_le_add_left h3 _))
    exact_mod_cast this
  calc ((bounded_coordinate_condition_set C i k i' k' X).ncard : ℝ)
      ≤ (kernel_vanishes_on_range_complement.ncard : ℝ) +
        ∑ β ∈ s, (((fun u => componentwise_lift (β.β u)) '' abc_analytic_foundation.H.restricted_determinant_set β i k i' k' X).ncard : ℝ) := h5
    _ ≤ (kernel_vanishes_on_range_complement.ncard : ℝ) * X ^ ε + ∑ β ∈ s, max (Cb β) 0 * X ^ ε := by
        gcongr with β hβ
        · exact le_mul_of_one_le_right (Nat.cast_nonneg _) hX1
        · exact h4 β hβ
    _ = ((kernel_vanishes_on_range_complement.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0) * X ^ ε := by
        rw [add_mul, Finset.sum_mul]

theorem no_ratio_for_disjoint_indices (j_condition_exists : abc_analytic_foundation.J.j_condition_lattice_pair_exists) {n : ℕ} (C : step_function_structure_matrix_step_filtration_foundations n) (T : Fin n → Prop)
    (h_span_insert : ∀ a, T a → a ∉ C.S → ¬ is_algebraic_conjugate (C.c a))
    (h_integral : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ j_related_by_hecke N (C.c a) (C.c b))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {a b : Fin n} (ha : T a) (hb : T b) (haS : a ∉ C.S)
    (h_lin_indep_5 : b ∉ C.S) {M : ℕ} (hr : root_coefficient_relations M x a b) : False := by
  have hxa : x a = C.c a := C.const a haS x hx
  have hxb : x b = C.c b := C.const b h_lin_indep_5 x hx
  have hm := hr.1
  rw [hxa, hxb] at hm
  by_cases hab : a = b
  · subst hab
    exact h_span_insert a ha haS ((j_condition_exists _).2 ⟨M, hr.2 rfl, hm⟩)
  · exact h_integral a b ha hb haS h_lin_indep_5 hab M hm

theorem index_type_constructor (height_sum_bound_4 : abc_analytic_foundation.J.relation_axioms) (j_condition_exists : abc_analytic_foundation.J.j_condition_lattice_pair_exists) {n : ℕ} (C : step_function_structure_matrix_step_filtration_foundations n) (T : Fin n → Prop)
    (h_span_insert : ∀ a, T a → a ∉ C.S → ¬ is_algebraic_conjugate (C.c a))
    (h_integral : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ j_related_by_hecke N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (factorial_degree_bound : T k) (h_perturbed : T i') (h_tkprime : T k')
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : root_coefficient_relations N x i k) (hr' : root_coefficient_relations N' x i' k')
    (a v : Fin n) (ha : a = i ∨ a = k) (imaginary_part_inequality : a ≠ i') (main_implication_one_holds_number_theoretic_transfer : a ≠ k') (haS : a ∉ C.S)
    (h_mem_set_4 : v ∈ C.S) (ratio_le_sum_cross : v = i ∨ v = k) (hv' : v = i' ∨ v = k')
    (h_rk_apply : ∀ w ∈ C.S, (w = i' ∨ w = k') → (w = i ∨ w = k)) : False := by
  have last_component_4 : T a := by rcases ha with rfl | rfl <;> assumption
  have hav : a ≠ v := fun h => haS (h ▸ h_mem_set_4)
  have hva : j_related_by_hecke N (x v) (x a) := by
    rcases ha with rfl | rfl <;> rcases ratio_le_sum_cross with rfl | rfl
    · exact absurd rfl hav
    · exact height_sum_bound_4.1 _ _ _ hr.1
    · exact hr.1
    · exact absurd rfl hav
  obtain ⟨a', ha', h_padic_val_bound, hrefl⟩ : ∃ a', (a' = i' ∨ a' = k') ∧ j_related_by_hecke N' (x v) (x a') ∧
      (v = a' → 2 ≤ N') := by
    rcases hv' with rfl | rfl
    · exact ⟨k', Or.inr rfl, hr'.1, hr'.2⟩
    · exact ⟨i', Or.inl rfl, height_sum_bound_4.1 _ _ _ hr'.1, fun h => hr'.2 h.symm⟩
  have h_ta : T a' := by rcases ha' with rfl | rfl <;> assumption
  have hxa : x a = C.c a := C.const a haS x hx
  by_cases h_mul_self_sqrt : v = a'
  · have homogeneous_component_mul_of_homogeneous : is_algebraic_conjugate (x v) := (j_condition_exists _).2 ⟨N', hrefl h_mul_self_sqrt, by rw [h_mul_self_sqrt] at h_padic_val_bound ⊢; exact h_padic_val_bound⟩
    have j_inv_algebraic_tau : is_algebraic_conjugate (x a) := (height_sum_bound_4.2.2 _ _ _ hva).1 homogeneous_component_mul_of_homogeneous
    rw [hxa] at j_inv_algebraic_tau
    exact h_span_insert a last_component_4 haS j_inv_algebraic_tau
  · have h_a_not_in_c : a' ∉ C.S := by
      intro h
      have h1 := h_rk_apply a' h ha'
      have : a' = a := by
        simp only [Fin.ext_iff] at *
        omega
      rw [this] at ha'
      rcases ha' with h | h
      · exact imaginary_part_inequality h
      · exact main_implication_one_holds_number_theoretic_transfer h
    have h_le_trans : a ≠ a' := by
      intro h
      rw [← h] at ha'
      rcases ha' with h | h
      · exact imaginary_part_inequality h
      · exact main_implication_one_holds_number_theoretic_transfer h
    obtain ⟨K, hK⟩ := height_sum_bound_4.2.1 _ _ _ _ _ (height_sum_bound_4.1 _ _ _ hva) h_padic_val_bound
    have h_x_eq_const : x a' = C.c a' := C.const a' h_a_not_in_c x hx
    rw [hxa, h_x_eq_const] at hK
    exact h_integral a a' last_component_4 h_ta haS h_a_not_in_c h_le_trans K hK

theorem no_two_disjoint_pairs_in_relation (height_sum_bound_4 : abc_analytic_foundation.J.relation_axioms) (j_condition_exists : abc_analytic_foundation.J.j_condition_lattice_pair_exists) {n : ℕ} (C : step_function_structure_matrix_step_filtration_foundations n) (T : Fin n → Prop)
    (h_span_insert : ∀ a, T a → a ∉ C.S → ¬ is_algebraic_conjugate (C.c a))
    (h_integral : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ j_related_by_hecke N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (factorial_degree_bound : T k) (h_perturbed : T i') (h_tkprime : T k')
    (kernel_nonzero : s(i, k) ≠ s(i', k'))
    (h1 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k'))
    (h2 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : root_coefficient_relations N x i k) (hr' : root_coefficient_relations N' x i' k') :
    False := by
  by_cases hA : ∃ v, v ∈ C.S ∧ (v = i ∨ v = k)
  swap
  · have hi : i ∉ C.S := fun h => hA ⟨i, h, Or.inl rfl⟩
    have hk : k ∉ C.S := fun h => hA ⟨k, h, Or.inr rfl⟩
    exact no_ratio_for_disjoint_indices j_condition_exists C T h_span_insert h_integral hx hTi factorial_degree_bound hi hk hr
  by_cases hB : ∃ v, v ∈ C.S ∧ (v = i' ∨ v = k')
  swap
  · have hi : i' ∉ C.S := fun h => hB ⟨i', h, Or.inl rfl⟩
    have hk : k' ∉ C.S := fun h => hB ⟨k', h, Or.inr rfl⟩
    exact no_ratio_for_disjoint_indices j_condition_exists C T h_span_insert h_integral hx h_perturbed h_tkprime hi hk hr'
  obtain ⟨v, h_mem_set_4, ratio_le_sum_cross⟩ := hA
  obtain ⟨w, w_in_s, hw⟩ := hB
  have h_remaining_cond : ∀ u ∈ C.S, (u = i ∨ u = k) → (u = i' ∨ u = k') := by
    intro u hu hu'
    by_contra hc
    exact h1 ⟨u, w, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), w_in_s, hw⟩
  have h_set_membership : ∀ u ∈ C.S, (u = i' ∨ u = k') → (u = i ∨ u = k) := by
    intro u hu hu'
    by_contra hc
    exact h2 ⟨u, v, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), h_mem_set_4, ratio_le_sum_cross⟩
  have four : ¬ ((i = i' ∨ i = k') ∧ (k = i' ∨ k = k') ∧ (i' = i ∨ i' = k) ∧
      (k' = i ∨ k' = k)) := by
    intro h
    apply kernel_nonzero
    rw [Sym2.eq_iff]
    simp only [Fin.ext_iff] at h ⊢
    omega
  by_cases c1 : i = i' ∨ i = k'
  · by_cases c2 : k = i' ∨ k = k'
    · by_cases matrix_divisibility_implies_subspace_preservation : i' = i ∨ i' = k
      · by_cases four_element_fin_vector : k' = i ∨ k' = k
        · exact four ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩
        · replace four_element_fin_vector := not_or.1 four_element_fin_vector
          have hS : k' ∉ C.S := fun h => by
            rcases h_set_membership k' h (Or.inr rfl) with h' | h'
            · exact four_element_fin_vector.1 h'
            · exact four_element_fin_vector.2 h'
          exact index_type_constructor height_sum_bound_4 j_condition_exists C T h_span_insert h_integral i' k' i k h_perturbed h_tkprime hTi factorial_degree_bound hx hr' hr k' w
            (Or.inr rfl) four_element_fin_vector.1 four_element_fin_vector.2 hS w_in_s hw (h_set_membership w w_in_s hw) h_remaining_cond
      · replace matrix_divisibility_implies_subspace_preservation := not_or.1 matrix_divisibility_implies_subspace_preservation
        have hS : i' ∉ C.S := fun h => by
          rcases h_set_membership i' h (Or.inl rfl) with h' | h'
          · exact matrix_divisibility_implies_subspace_preservation.1 h'
          · exact matrix_divisibility_implies_subspace_preservation.2 h'
        exact index_type_constructor height_sum_bound_4 j_condition_exists C T h_span_insert h_integral i' k' i k h_perturbed h_tkprime hTi factorial_degree_bound hx hr' hr i' w
          (Or.inl rfl) matrix_divisibility_implies_subspace_preservation.1 matrix_divisibility_implies_subspace_preservation.2 hS w_in_s hw (h_set_membership w w_in_s hw) h_remaining_cond
    · replace c2 := not_or.1 c2
      have hS : k ∉ C.S := fun h => by
        rcases h_remaining_cond k h (Or.inr rfl) with h' | h'
        · exact c2.1 h'
        · exact c2.2 h'
      exact index_type_constructor height_sum_bound_4 j_condition_exists C T h_span_insert h_integral i k i' k' hTi factorial_degree_bound h_perturbed h_tkprime hx hr hr' k v
        (Or.inr rfl) c2.1 c2.2 hS h_mem_set_4 ratio_le_sum_cross (h_remaining_cond v h_mem_set_4 ratio_le_sum_cross) h_set_membership
  · replace c1 := not_or.1 c1
    have hS : i ∉ C.S := fun h => by
      rcases h_remaining_cond i h (Or.inl rfl) with h' | h'
      · exact c1.1 h'
      · exact c1.2 h'
    exact index_type_constructor height_sum_bound_4 j_condition_exists C T h_span_insert h_integral i k i' k' hTi factorial_degree_bound h_perturbed h_tkprime hx hr hr' i v
      (Or.inl rfl) c1.1 c1.2 hS h_mem_set_4 ratio_le_sum_cross (h_remaining_cond v h_mem_set_4 ratio_le_sum_cross) h_set_membership

end

end abc_analytic_foundation.E.cardinality_bounds_and_index_symmetry

namespace abc_analytic_foundation.E

open abc_analytic_foundation

theorem e_condition_prop_implies : e_condition_prop := by
  intro lam_pow_bound h_extra_64 h_kernel_nonzero_12 h_k_prime h_h_ge_eight n C i k i' k' kernel_nonzero h_ae_linear h_span_insert h_integral ε hε
  classical
  let T : Fin n → Prop := fun a => a = i ∨ a = k ∨ a = i' ∨ a = k'
  have hT : ∀ a, T a → a ∈ ({i, k, i', k'} : Finset (Fin n)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have h_std_index_eq : ∀ a, T a → a ∉ C.S → ¬ is_algebraic_conjugate (C.c a) := fun a ha haS => h_span_insert a (hT a ha) haS
  have h_pair_separation : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ,
      ¬ j_related_by_hecke N (C.c a) (C.c b) := fun a b ha hb haS h_lin_indep_5 hab =>
    h_integral a (hT a ha) b (hT b hb) haS h_lin_indep_5 hab
  have hTi : T i := Or.inl rfl
  have factorial_degree_bound : T k := Or.inr (Or.inl rfl)
  have h_perturbed : T i' := Or.inr (Or.inr (Or.inl rfl))
  have h_tkprime : T k' := Or.inr (Or.inr (Or.inr rfl))
  by_cases h1 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k')
  · obtain ⟨v1, v2, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six⟩ := h1
    exact cardinality_bounds_and_index_symmetry.cardinality_bound_by_power lam_pow_bound h_extra_64.2 h_h_ge_eight C i k i' k' v1 v2 h_ae_linear a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six ε hε
  by_cases h2 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k)
  · obtain ⟨v1, v2, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six⟩ := h2
    have h_bound_78 : ∀ P : analytic_data_structure n, Over P C → Indep P (abc_analytic_foundation.H.analytic_log_bound C.S i' k' i k) := fun P hP => by
      rw [← cardinality_bounds_and_index_symmetry.finset_set_symmetry_in_indices]
      exact h_ae_linear P hP
    obtain ⟨C0, valuation_compat_3⟩ :=
      cardinality_bounds_and_index_symmetry.cardinality_bound_by_power lam_pow_bound h_extra_64.2 h_h_ge_eight C i' k' i k v1 v2 h_bound_78 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six ε hε
    refine ⟨C0, fun X hX => ?_⟩
    rw [cardinality_bounds_and_index_symmetry.set_symmetry_in_indices]
    exact valuation_compat_3 X hX
  have hempty : ∀ X : ℝ, bounded_coordinate_condition_set C i k i' k' X = ∅ := by
    intro X
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, N, N', -, -, hr, hr'⟩
    exact cardinality_bounds_and_index_symmetry.no_two_disjoint_pairs_in_relation h_kernel_nonzero_12 h_k_prime.2.1 C T h_std_index_eq h_pair_separation i k i' k' hTi factorial_degree_bound h_perturbed h_tkprime kernel_nonzero h1 h2
      hx hr hr'
  refine ⟨0, fun X _ => ?_⟩
  rw [hempty X]
  simp

end abc_analytic_foundation.E
