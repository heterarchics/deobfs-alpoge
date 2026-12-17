module

public import Proofs.descent_convergence_norm

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
open scoped NNReal

variable {𝔏 : Type*} [valued_complete_lattice 𝔏] {X : Type*} [MetricSpace X]

namespace retraction_structure

variable (S : retraction_structure 𝔏 X) {is_admissible_packing : Set (step_function_structure_entropy_decomposition_determinant 𝔏)} {Y : Finset (step_function_structure_entropy_decomposition_determinant 𝔏)} {P : Finset (step_function_structure_entropy_decomposition_determinant 𝔏 × step_function_structure_entropy_decomposition_determinant 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem descent_target_property.drop (hΛ : Λ ∈ S.term_index_type) (hst : S.descent_target_property is_admissible_packing Y P e ε Λ) (hL : good_pair_set_condition Y P r)
    (normalized_cross_term : approximation_set_condition Y r' κ is_admissible_packing) {A : ℝ≥0} {u z w : step_function_structure_entropy_decomposition_determinant 𝔏} (lex_value_group : A • u ∈ Y) (hu : is_zero_element u)
    (hz : z ∈ is_admissible_packing) (hw : is_zero_element w) (h_submodule_le : A • w ∈ is_admissible_packing) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.defect_term Λ z (S.R Λ (A • (u ⊞₂ w))) - S.defect_term Λ z (S.R Λ (A • w))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) := by
  have hcb : ∀ p q : step_function_structure_entropy_decomposition_determinant 𝔏, is_zero_element p → is_zero_element q → is_zero_element (p ⊞₂ q) := by
    intro p q hp hq
    have h1 := normed_smul_metric_space.additive_pairing (step_function_structure_entropy_decomposition_determinant.const (1 : ℝ) : step_function_structure_entropy_decomposition_determinant 𝔏) p q
    have h2 := normed_smul_metric_space.additive_pairing (step_function_structure_entropy_decomposition_determinant.const (-1 : ℝ) : step_function_structure_entropy_decomposition_determinant 𝔏) p q
    simp only [step_function_structure_entropy_decomposition_determinant.pairing_const_left] at h1 h2
    unfold is_zero_element at hp hq ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨h_continuous_ext, -⟩ := hL
  obtain ⟨h_good_subset_2, -⟩ := h_continuous_ext _ lex_value_group
  obtain ⟨coeff_complex_height_bound, -, hzr, h_y_lt_im⟩ := normalized_cross_term z hz
  obtain ⟨h_cross_term_4, h_cross_term, -, cross_term_bound⟩ := normalized_cross_term _ h_submodule_le
  have hr' : 0 ≤ r' := (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 z).trans hzr
  have hn1 : S.R Λ (A • w) ∈ S.reachable_set_iterate is_admissible_packing Λ 1 := Or.inr ⟨Λ, Set.mem_singleton _, A • w, h_submodule_le, rfl⟩
  have hn2 : S.R Λ (A • w) ∈ S.reachable_set_iterate is_admissible_packing Λ 2 := Or.inl hn1
  have epsilon_bound : S.R (S.R Λ (A • w)) z ∈ S.reachable_set_iterate is_admissible_packing Λ 2 :=
    Or.inr ⟨S.R Λ (A • w), hn1, z, hz, rfl⟩
  obtain ⟨a, ha⟩ := h_cross_term
  have hnB : S.R Λ (A • w) ∈ S.term_index_type := S.cartan_closure Λ hΛ _ h_cross_term_4 a ha
  have h_abs_le_lower := (abs_le.mp (cross_term_bound _ lex_value_group)).1
  have inner_prod_bound_2 : |inner_product_form (A • u) z| ≤ κ := h_y_lt_im _ lex_value_group
  have hg1 : S.defect_term (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) z) ≤ e + κ := by
    have h1 := hst.degree_difference_bound _ epsilon_bound _ lex_value_group
    have h2 := S.inner_product_bound_3 Λ hΛ (A • u) (A • w) h_good_subset_2 h_cross_term_4
    unfold defect_term at h1 ⊢
    linarith
  have hswap := S.f_bound_by_rho_sqrt hnB h_good_subset_2 coeff_complex_height_bound inner_prod_bound_2 hg1 (by linarith)
    (by linarith : norm_from_origin z ≤ r' + 1) (by linarith : (1 : ℝ) ≤ r' + 1)
  have h_div_le_3 : e + κ + κ = e + 2 * κ := by ring
  rw [h_div_le_3] at hswap
  have ideal_restriction_norm_bound := S.inner_product_bound_3 _ hnB z (A • u) coeff_complex_height_bound h_good_subset_2
  have h_inner_neg : -κ ≤ inner_product_form z (A • u) := by
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
    exact (abs_le.mp inner_prod_bound_2).1
  have height_product_bound_height_invariance_and_dependence : A • (u ⊞₂ w) = A • u ⊞₂ A • w := normed_smul_metric_space.smul_dist_add A u w
  have h_ih_result_2 : S.negative_inner_sum Λ (A • u) (A • w) ≤ e + κ := by
    have h1 := hst.degree_difference_bound _ hn2 _ lex_value_group
    unfold negative_inner_sum
    linarith
  have modular_difference_expression_derivative := S.dist_composition_bound hΛ h_good_subset_2 h_cross_term_4 ⟨a, ha⟩
  rw [← height_product_bound_height_invariance_and_dependence] at modular_difference_expression_derivative
  have hd : dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
    calc _ = √(dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ √(2 * (e + κ)) := Real.sqrt_le_sqrt (by linarith)
  have hm1 : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := by
    apply S.mem_z Λ hΛ
    rw [height_product_bound_height_invariance_and_dependence]
    exact hcb _ _ h_good_subset_2 h_cross_term_4
  have exponential_inverse_for_level_two : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.mem_z _ hnB _ h_good_subset_2
  have hlip := S.b_lipschitz _ hm1 _ exponential_inverse_for_level_two z 0 coeff_complex_height_bound step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  rw [S.prime_pl_coeff_zero _ hm1, S.prime_pl_coeff_zero _ exponential_inverse_for_level_two, sub_zero, sub_zero] at hlip
  have linear_le_tower : |S.b z (S.R Λ (A • (u ⊞₂ w))) - S.b z (S.R (S.R Λ (A • w)) (A • u))| ≤
      r' * √(2 * (e + κ)) :=
    hlip.trans (mul_le_mul hzr hd dist_nonneg hr')
  have hpos : 0 ≤ 2 * (r' + 1) * √(e + 2 * κ) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have hsq : 0 ≤ r' * √(2 * (e + κ)) := mul_nonneg hr' (Real.sqrt_nonneg _)
  unfold defect_term at hswap ⊢
  rw [abs_le] at linear_le_tower ⊢
  constructor <;> linarith [linear_le_tower.1, linear_le_tower.2]

end retraction_structure

end spectral_character_approximation.matroid_extension
