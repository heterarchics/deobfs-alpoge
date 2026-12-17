module
public import Proofs.field_step_inequality

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem swap (s w : OnePoint K) (ε : ℝ≥0) {g o₁ o₂ β β' : ℝ} {z₀ n' y y' : M.F} {ζ ω : linear_recurrence_and_polynomial_bounds p M}
    (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z₀ n') (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate z₀ n' y)
    (cl_plus_aj_bound : ε * norm_from_origin y ^ 2 - g ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s (z₀ ⊞₂ ε • y) ζ - martingale_type_via_monotone_linear_growth.lipschitz_extension s z₀ ζ)
    (hζ : norm_from_origin ζ ^ 2 ≤ norm_from_origin y ^ 2 + o₁) (hω : ω.martingale_integrable) (hβ : β ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s z₀ ω - ω.sup_value)
    (last_component_7 : dist (ω.support_pair w) y' ≤ o₂) (hβ' : -β' ≤ inner_product_form y' n') :
    ε * inner_product_form ζ ω ≤ ε * inner_product_form y' y + β' - β + o₂ * (norm_from_origin z₀ + ε * norm_from_origin y) +
      norm_from_origin ω * √(ε ^ 2 * o₁ + 2 * ε * g) := by
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : M.F, z₁ = z₀ ⊞₂ ε • y := ⟨_, rfl⟩
  rw [← hz₁] at cl_plus_aj_bound
  have hε : (0 : ℝ) ≤ ε := ε.2
  have hdist : dist z₀ z₁ = ε * norm_from_origin y := by rw [hz₁, dist_op_right, norm_smul_nnreal]
  have ball_bounded_prop := martingale_type_via_monotone_linear_growth.eval_triangle_inequality_martingale_evaluation_projection_properties (ξ := ε • ζ) (η := ω) (s := s) (z := z₀) (z' := z₁)
  rw [martingale_type_via_monotone_linear_growth.eval_smul_martingale_evaluation_projection_properties, martingale_type_via_monotone_linear_growth.eval_smul_martingale_evaluation_projection_properties, norm_smul_nnreal, inner_smul_left_nnreal, hdist] at ball_bounded_prop
  have hsq : (ε * norm_from_origin y) ^ 2 + (ε * norm_from_origin ζ) ^ 2 - 2 * (ε * martingale_type_via_monotone_linear_growth.lipschitz_extension s z₁ ζ - ε * martingale_type_via_monotone_linear_growth.lipschitz_extension s z₀ ζ) ≤
      ε ^ 2 * o₁ + 2 * ε * g := by
    have h1 := mul_le_mul_of_nonneg_left hζ (sq_nonneg (ε : ℝ))
    have h2 := mul_le_mul_of_nonneg_left cl_plus_aj_bound hε
    nlinarith
  have bounded_integral_power_and_root := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (norm_nonneg_normed_cone_structure_3 ω)
  have extended_node_to_base := field_step_inequality p s w z₁ hω
  have ho₂ : 0 ≤ o₂ := dist_nonneg.trans last_component_7
  have hfy : inner_product_form (ω.support_pair w) z₁ - inner_product_form y' z₁ ≤ norm_from_origin z₁ * o₂ := by
    have h := inner_lipschitz_in_second_arg z₁ (ω.support_pair w) y'
    rw [inner_symm_normed_cone_structure z₁, inner_symm_normed_cone_structure z₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left last_component_7 (norm_nonneg_normed_cone_structure_3 _))
  have hnz : norm_from_origin z₁ ≤ norm_from_origin z₀ + ε * norm_from_origin y := by
    have hs := norm_sq_expansion z₀ (ε • y)
    have hcs := (abs_le.mp (inner_le_norm_mul_norm_normed_cone_structure_3 z₀ (ε • y))).2
    rw [← hz₁] at hs
    rw [norm_smul_nnreal] at hs hcs
    nlinarith [norm_nonneg_normed_cone_structure_3 z₀, norm_nonneg_normed_cone_structure_3 y, norm_nonneg_normed_cone_structure_3 z₁, mul_nonneg hε (norm_nonneg_normed_cone_structure_3 y)]
  have hfo : norm_from_origin z₁ * o₂ ≤ o₂ * (norm_from_origin z₀ + ε * norm_from_origin y) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnz ho₂
  have fiber_product_construction : z₁ ⊞₂ n' = ε • y := by
    rw [hz₁, op_commutativity z₀, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.between_add_n_identity h_le_two_s_minus_t (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_smul_x h_le_two_s_minus_t hk ε)]
  have height_product_bound_height_invariance_and_dependence := additive_pairing y' z₁ n'
  rw [fiber_product_construction, inner_smul_right_normed_cone_structure] at height_product_bound_height_invariance_and_dependence
  have hc : √(ε ^ 2 * o₁ + 2 * ε * g) * norm_from_origin ω = norm_from_origin ω * √(ε ^ 2 * o₁ + 2 * ε * g) := mul_comm _ _
  linarith

end additive_combinatorics_sieve.Field.main_existence_theorem
