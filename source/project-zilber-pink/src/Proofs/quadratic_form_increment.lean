module
public import Proofs.admissible_valuation_limit

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem power_param (s : OnePoint K) (θ ε : ℝ≥0) (h_siegel_exists : 0 < θ) (h_theta_le_bound : θ < 1) (hε : 0 < ε) {m o tolerance_epsilon : ℝ}
    {z₀ y : M.F} {ζ : linear_recurrence_and_polynomial_bounds p M}
    (h1 : m / θ - o ≤ martingale_type_via_monotone_linear_growth.derivation_image s (θ⁻¹ • z₀) ζ)
    (h2 : (ε / (1 - θ) : ℝ≥0) * p_adic_norm_formula y ^ 2 - o ≤ martingale_type_via_monotone_linear_growth.derivation_image s ((ε / (1 - θ)) • y) ζ)
    (h3 : fin_sum_inclusion z₀ y ≤ m) (h4 : dist (ζ.box_sum_over_finite_set s) y ≤ tolerance_epsilon) :
    ε * p_adic_norm_formula y ^ 2 - o - p_adic_norm_formula z₀ * tolerance_epsilon ≤ martingale_type_via_monotone_linear_growth.derivation_image s (z₀ ⊞₂ ε • y) ζ - martingale_type_via_monotone_linear_growth.derivation_image s z₀ ζ := by
  have h_theta_lt_one : (θ : ℝ) < 1 := by exact_mod_cast h_theta_le_bound
  have theta_pos_2 : (0 : ℝ) < θ := by exact_mod_cast h_siegel_exists
  have hsub : ((1 - θ : ℝ≥0) : ℝ) = 1 - θ := NNReal.coe_sub h_theta_le_bound.le
  have kernel_nonzero : (1 - θ : ℝ≥0) ≠ 0 := by
    intro h
    have := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    simp only [hsub, NNReal.coe_zero] at this
    linarith
  have ht : (1 - (θ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hA : (1 - (1 - (θ : ℝ))).toNNReal = θ := by
    rw [sub_sub_cancel]; exact Real.toNNReal_coe
  have hB : (1 - (θ : ℝ)).toNNReal = 1 - θ := by
    rw [← hsub]; exact Real.toNNReal_coe
  have h_sum_bound_20 : katet_metric_space.to_transfer_data (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) = z₀ ⊞₂ ε • y := by
    rw [normed_smul_metric_space.geodesic_eq_op _ _ ht, hA, hB, smul_smul, smul_smul, mul_inv_cancel₀ h_siegel_exists.ne',
      mul_div_cancel₀ _ kernel_nonzero, one_smul]
  have hcon := martingale_type_via_monotone_linear_growth.sup_norm_continuous (ξ := ζ) (s := s) (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) ht
  simp only [sub_sub_cancel] at hcon
  rw [h_sum_bound_20] at hcon
  have last_component_5 := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (ξ := ζ) (s := s) (z := z₀)
  have hlip := normed_smul_metric_space.inner_lipschitz_in_second_arg z₀ (ζ.box_sum_over_finite_set s) y
  have h_abs_le_lower : p_adic_norm_formula z₀ * dist (ζ.box_sum_over_finite_set s) y ≤ p_adic_norm_formula z₀ * tolerance_epsilon :=
    mul_le_mul_of_nonneg_left h4 (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 z₀)
  have hc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = (ε : ℝ) / (1 - θ) := by
    rw [NNReal.coe_div, hsub]
  rw [hc] at h2
  have e1 : (θ : ℝ) * (m / θ - o) = m - θ * o := by
    field_simp
  have e2 : (1 - (θ : ℝ)) * ((ε : ℝ) / (1 - θ) * p_adic_norm_formula y ^ 2 - o) = ε * p_adic_norm_formula y ^ 2 - (1 - θ) * o := by
    have : (1 - (θ : ℝ)) ≠ 0 := by linarith
    field_simp
  have matrix_right_inverse := mul_le_mul_of_nonneg_left h1 theta_pos_2.le
  have matrix_left_inverse := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - θ)
  rw [e1] at matrix_right_inverse
  rw [e2] at matrix_left_inverse
  linarith

end additive_combinatorics_sieve.Field.main_existence_theorem
