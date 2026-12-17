module
public import Proofs.cone_average_scaling
public import Proofs.cone_max_gaussian_bounds
public import Proofs.indicator_closure_inner_product
public import Proofs.inner_product_identities

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_coefficient_and_variance_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {N : Finset (OnePoint (ZMod p))}

theorem card_inv_mul_card_eq_one (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ * N.card = 1 :=
  inv_mul_cancel₀ (by exact_mod_cast (show N.card ≠ 0 by omega))

theorem card_inv_le_one (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ≥0) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  calc (N.card : ℝ≥0)⁻¹ = (N.card : ℝ≥0)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
    _ = 1 := card_inv_mul_card_eq_one hk

theorem card_inv_le_one_minus_card_inv (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h3 : (3 : ℝ≥0) ≤ N.card := by exact_mod_cast hk
  have h : (N.card : ℝ≥0)⁻¹ * 3 ≤ 1 := by
    calc (N.card : ℝ≥0)⁻¹ * 3 ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
      _ = 1 := card_inv_mul_card_eq_one hk
  apply le_tsub_of_add_le_right
  calc (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ (N.card : ℝ≥0)⁻¹ * 3 := by
        rw [mul_comm, show (3 : ℝ≥0) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
        exact le_add_of_nonneg_right zero_le'
    _ ≤ 1 := h

theorem pointwise_domination_of_coefficients {m : ℕ} {f g : ℕ → ℝ → ℝ≥0} {x₀ x₁ y₀ y₁ : ℝ≥0}
    (hf : ∀ i, f i = (if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) • indicator_nnreal_module_map_teichmuller U)
    (hg : ∀ i, g i = (if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) • indicator_nnreal_module_map_teichmuller U) (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) :
    ∀ i μ, f i μ ≤ g i μ := by
  intro i μ
  rw [hf, hg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs
  · exact h₀
  · exact h₁
  · exact le_rfl

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n m : ℕ} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

theorem bilinear_form_evaluation_identity (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    fin_sum_inclusion (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v)
                       (cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) =
      (2 * m + 1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) := by
  have epsilon_minus_one_mem := card_inv_le_one hk
  have hb := single_coefficient_property hU hUI hm 1 le_rfl (coefficient_succ_formula (U := U) m)
  have he := single_coefficient_property hU hUI hm 0 (zero_le') (coefficient_base_formula (U := U) m)
  have hB := single_coefficient_property hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (epsilon_coefficient_upper_formula (U := U) m _)
  have h_k_exists_3 := single_coefficient_property hU hUI hm (N.card : ℝ≥0)⁻¹ epsilon_minus_one_mem (epsilon_coefficient_lower_formula (U := U) m _)
  have h1 := pointwise_domination_of_coefficients (coefficient_base_formula (U := U) m) (coefficient_succ_formula (U := U) m) le_rfl (zero_le')
  have h2 := pointwise_domination_of_coefficients (epsilon_coefficient_lower_formula (U := U) m (N.card : ℝ≥0)⁻¹) (epsilon_coefficient_upper_formula (U := U) m _) le_rfl (card_inv_le_one_minus_card_inv hk)
  rw [cross_entropy_additivity_same_point S hb hB he h_k_exists_3 (fun i μ _ => h1 i μ) (fun i μ _ => h2 i μ) hE,
    bilinear_form_sum_scalar_family hUI n _ _ (coefficient_succ_formula m) (epsilon_coefficient_upper_formula m _), bilinear_form_sum_scalar_family hUI n _ _ (coefficient_base_formula m) (epsilon_coefficient_lower_formula m _),
    sum_split_product_two_values hm, sum_split_product_two_values hm, NNReal.coe_sub epsilon_minus_one_mem]
  push_cast
  ring

theorem quadratic_form_evaluation_identity (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) :
    p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 =
      (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) := by
  have epsilon_minus_one_mem := card_inv_le_one hk
  have hB := single_coefficient_property hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (epsilon_coefficient_upper_formula (U := U) m _)
  have h_k_exists_3 := single_coefficient_property hU hUI hm (N.card : ℝ≥0)⁻¹ epsilon_minus_one_mem (epsilon_coefficient_lower_formula (U := U) m _)
  have h2 := pointwise_domination_of_coefficients (epsilon_coefficient_lower_formula (U := U) m (N.card : ℝ≥0)⁻¹) (epsilon_coefficient_upper_formula (U := U) m _) le_rfl (card_inv_le_one_minus_card_inv hk)
  rw [← norm_sq_eq_sq_norm, cross_entropy_additivity_same_point S hB hB h_k_exists_3 h_k_exists_3 (fun i μ _ => h2 i μ) (fun i μ _ => h2 i μ) hE,
    bilinear_form_sum_scalar_family hUI n _ _ (epsilon_coefficient_upper_formula m _) (epsilon_coefficient_upper_formula m _), bilinear_form_sum_scalar_family hUI n _ _ (epsilon_coefficient_lower_formula m _) (epsilon_coefficient_lower_formula m _),
    sum_split_product_two_values hm, sum_split_product_two_values hm, NNReal.coe_sub epsilon_minus_one_mem]
  push_cast
  ring

theorem averaged_bilinear_scaling (hW : prime_interval_and_condition_prop) (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    (cone_element_from_finset N fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v).box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p v) = (N.card : ℝ≥0) • cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v := by
  rw [cone_max_via_embedding, cone_average_scaling_identity S hW hU hUI hm hk hE v]

theorem sum_of_squares_identity_cone_coefficient_and_variance_identities (hW : prime_interval_and_condition_prop) (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) :
    p_adic_norm_formula (cone_element_from_finset N fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v) ^ 2 = (N.card : ℝ) ^ 2 *
      ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) := by
  rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 _ (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p))), averaged_bilinear_scaling S hW hU hUI hm hk hE,
    norm_smul_nnreal, mul_pow, quadratic_form_evaluation_identity S hU hUI hm hk hE]
  push_cast
  ring

theorem variance_upper_bound_cone_coefficient_and_variance_identities (hW : prime_interval_and_condition_prop) (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v) (cone_element_from_finset N fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v) ≤
      (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) := by
  refine (martingale_type_via_monotone_linear_growth.sup_norm_upper_bound _ _ _).trans (le_of_eq ?_)
  rw [averaged_bilinear_scaling S hW hU hUI hm hk hE, inner_smul_right_normed_cone_structure, bilinear_form_evaluation_identity S hU hUI hm hk hE]
  push_cast
  ring

theorem variance_decomposition_cone_coefficient_and_variance_identities :
    (cone_element_from_finset N fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v).digit_weighted_with_piecewise_gamma = ∑ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v) (cone_element_from_finset N fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v) - p_adic_norm_formula (cone_element_from_finset N fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v) ^ 2 := by
  have h := (cone_map_composition_cone_evaluation_decomposition N fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v).eq
  unfold martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration at h
  rw [Finset.sum_map] at h
  simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] at h
  linarith

end additive_combinatorics_sieve.Cone.cone_coefficient_and_variance_identities
