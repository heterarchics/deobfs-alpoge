module
public import Proofs.box_coordinate_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.entropy_box_overflow_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem sqrt_h_inequality {P M analytic_tangent_kernel_series T h : ℝ} (left_kernel_of_one_minus_eps : 2 ≤ analytic_tangent_kernel_series) (hT : 100 ≤ T) (hP0 : 0 ≤ P) (eq_inv_right : P ≤ M)
    (hh : h ≤ P * ((1 / analytic_tangent_kernel_series) * Real.log (1 / (1 / analytic_tangent_kernel_series)) + 2 * (1 / analytic_tangent_kernel_series) +
      ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹))) :
    2 * √h ≤ √M * (4 * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + 4 / T) := by
  have j_squared_eq_neg_one : 0 < analytic_tangent_kernel_series := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have h_log_norm_eq_2 : Real.log 2 ≤ Real.log analytic_tangent_kernel_series := Real.log_le_log (by norm_num) left_kernel_of_one_minus_eps
  have linear_le_tower := Real.log_two_gt_d9
  have hx0 : 0 ≤ 10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series := div_nonneg (by linarith) j_squared_eq_neg_one.le
  have ha : (1 / analytic_tangent_kernel_series) * Real.log (1 / (1 / analytic_tangent_kernel_series)) + 2 * (1 / analytic_tangent_kernel_series) ≤ 10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series := by
    rw [one_div_one_div]
    have e : (1 / analytic_tangent_kernel_series) * Real.log analytic_tangent_kernel_series + 2 * (1 / analytic_tangent_kernel_series) = (Real.log analytic_tangent_kernel_series + 2) / analytic_tangent_kernel_series := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) j_squared_eq_neg_one.le
  have hb : (T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹ ≤ (1 / T) ^ 2 := by
    have h_ten_pow_le : Real.log (1 / (T ^ 8)⁻¹) = 8 * Real.log T := by
      rw [one_div, inv_inv, Real.log_pow]; norm_num
    have h_u_exists : Real.log T ≤ T := (Real.log_le_sub_one_of_pos valuation_subring_integral).trans (by linarith)
    have h5 : (100 : ℝ) ≤ T ^ 5 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    have reduction_coordinate_height_dichotomy : 100 * T ≤ T ^ 6 := by
      have nonzero_weight_existence_main_implication_chains_2 : T ^ 6 = T * T ^ 5 := by ring
      rw [nonzero_weight_existence_main_implication_chains_2]; nlinarith
    have hs0 : 0 ≤ (T ^ 8)⁻¹ := by positivity
    have hy : (1 / T) ^ 2 = (T ^ 8)⁻¹ * T ^ 6 := by
      have hT' : T ≠ 0 := valuation_subring_integral.ne'
      field_simp
    rw [h_ten_pow_le, hy]
    have hk : 8 * Real.log T + 2 ≤ T ^ 6 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hk hs0]
  set x := √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) with h_x_def
  have hxx : x ^ 2 = 10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series := Real.sq_sqrt hx0
  have h_nonempty_3 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ 1 / T := by positivity
  have h_mul_eq_one : 0 ≤ x ^ 2 + (1 / T) ^ 2 := by positivity
  have omega1_relation : 0 ≤ M := hP0.trans eq_inv_right
  have hab : h ≤ M * (x ^ 2 + (1 / T) ^ 2) := by
    have hsum : (1 / analytic_tangent_kernel_series) * Real.log (1 / (1 / analytic_tangent_kernel_series)) + 2 * (1 / analytic_tangent_kernel_series) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) ≤ x ^ 2 + (1 / T) ^ 2 := by
      rw [hxx]; linarith
    calc h ≤ _ := hh
      _ ≤ P * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_left hsum hP0
      _ ≤ M * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_right eq_inv_right h_mul_eq_one
  have hsq : √h ≤ √M * (x + 1 / T) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ x + 1 / T), ← Real.sqrt_mul omega1_relation]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg omega1_relation (mul_nonneg h_nonempty_3 hy0)]
  have b_mem_m : 0 ≤ √M := Real.sqrt_nonneg _
  have bounded_rational_projection_from_linear_map : 4 / T = 4 * (1 / T) := by ring
  rw [bounded_rational_projection_from_linear_map]
  nlinarith [mul_nonneg b_mem_m h_nonempty_3, mul_nonneg b_mem_m hy0]

end spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.entropy_box_overflow_bounds
