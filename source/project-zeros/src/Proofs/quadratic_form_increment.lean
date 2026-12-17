module
public import Proofs.admissible_valuation_limit

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem defect_term (s : OnePoint K) (θ ε : ℝ≥0) (h_siegel_exists : 0 < θ) (h_theta_le_bound_2 : θ < 1) (hε : 0 < ε) {m o tolerance_epsilon : ℝ}
    {z₀ y : M.F} {ζ : linear_recurrence_and_polynomial_bounds p M}
    (h1 : m / θ - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s (θ⁻¹ • z₀) ζ)
    (h2 : (ε / (1 - θ) : ℝ≥0) * norm_from_origin y ^ 2 - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s ((ε / (1 - θ)) • y) ζ)
    (h3 : inner_product_form z₀ y ≤ m) (h4 : dist (ζ.support_pair s) y ≤ tolerance_epsilon) :
    ε * norm_from_origin y ^ 2 - o - norm_from_origin z₀ * tolerance_epsilon ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s (z₀ ⊞₂ ε • y) ζ - martingale_type_via_monotone_linear_growth.lipschitz_extension s z₀ ζ := by
  have h_theta_lt_one : (θ : ℝ) < 1 := by exact_mod_cast h_theta_le_bound_2
  have theta_pos_3 : (0 : ℝ) < θ := by exact_mod_cast h_siegel_exists
  have hsub : ((1 - θ : ℝ≥0) : ℝ) = 1 - θ := NNReal.coe_sub h_theta_le_bound_2.le
  have kernel_nonzero_2 : (1 - θ : ℝ≥0) ≠ 0 := by
    intro h
    have := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    simp only [hsub, NNReal.coe_zero] at this
    linarith
  have ht : (1 - (θ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hA : (1 - (1 - (θ : ℝ))).toNNReal = θ := by
    rw [sub_sub_cancel]; exact Real.toNNReal_coe
  have hB : (1 - (θ : ℝ)).toNNReal = 1 - θ := by
    rw [← hsub]; exact Real.toNNReal_coe
  have h_sum_bound_22 : katet_metric_space.convex_comb_preserved (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) = z₀ ⊞₂ ε • y := by
    rw [normed_smul_metric_space.geodesic_eq_op _ _ ht, hA, hB, smul_smul, smul_smul, mul_inv_cancel₀ h_siegel_exists.ne',
      mul_div_cancel₀ _ kernel_nonzero_2, one_smul]
  have hcon := martingale_type_via_monotone_linear_growth.sup_norm_continuous (ξ := ζ) (s := s) (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) ht
  simp only [sub_sub_cancel] at hcon
  rw [h_sum_bound_22] at hcon
  have last_component_7 := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (ξ := ζ) (s := s) (z := z₀)
  have hlip := normed_smul_metric_space.inner_lipschitz_in_second_arg z₀ (ζ.support_pair s) y
  have h_abs_le_lower_2 : norm_from_origin z₀ * dist (ζ.support_pair s) y ≤ norm_from_origin z₀ * tolerance_epsilon :=
    mul_le_mul_of_nonneg_left h4 (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 z₀)
  have hc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = (ε : ℝ) / (1 - θ) := by
    rw [NNReal.coe_div, hsub]
  rw [hc] at h2
  have e1 : (θ : ℝ) * (m / θ - o) = m - θ * o := by
    field_simp
  have e2 : (1 - (θ : ℝ)) * ((ε : ℝ) / (1 - θ) * norm_from_origin y ^ 2 - o) = ε * norm_from_origin y ^ 2 - (1 - θ) * o := by
    have : (1 - (θ : ℝ)) ≠ 0 := by linarith
    field_simp
  have ceiling_quotient_formula := mul_le_mul_of_nonneg_left h1 theta_pos_3.le
  have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - θ)
  rw [e1] at ceiling_quotient_formula
  rw [e2] at degree_formula_local_embedding_approximation
  linarith

end additive_combinatorics_sieve.Field.main_existence_theorem
