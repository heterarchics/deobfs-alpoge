module
public import Proofs.composite_bound_functions
public import Proofs.injective_fiber_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem conjecture_implies_analytic_result_valuation_height_bounds_5_3 : conjecture_implies_analytic_result_valuation_height_bounds_5_2 := by
  intro C hC h_s_upper_bound h_intro_var_11 hLP h_intro_5 local_hyp h_root_intro
  obtain ⟨U, b', extension_defect, threshold_bound_indexing_construction, h_cubic, h_pow_le_pow_6⟩ := hLP
  have cone_element_from_finset : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hmax : max (C : ℝ) 1 = C := max_eq_left cone_element_from_finset
  intro M w hM hw hinv m γ hinj
  obtain ⟨u, b, hu, hwu, hb⟩ := hw
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hY : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
    have h_r_bound_le_qy : 1 / (4 * (M : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have h_defect_bound : (M : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h1 : 0 ≤ log ((C : ℝ) / (1 / (4 * (M : ℝ) ^ 2)) ^ 12) :=
      Real.log_nonneg ((one_le_div (pow_pos hY 12)).mpr
        ((pow_le_one₀ hY.le h_r_bound_le_qy).trans cone_element_from_finset))
    have h2 : 0 ≤ log (1 / (M * (1 / (4 * (M : ℝ) ^ 2)))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr h_defect_bound)
    refine h_root_intro C hC M 0 (1 / (4 * (M : ℝ) ^ 2)) 0 0 hM
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)) le_rfl fun D _ ↦ ?_
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg zero_le_two h1) (mul_nonneg (by positivity) h2))
  have hu0 : AnalyticAt ℂ u 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
    exact modular_power_series_analysis.analytic_on_ball_of_hasSum ε _ u (fun q hq ↦ hball (by simpa using hq)) 0
      (Metric.mem_ball_self hε)
  have h_r0_le_one : exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc _ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  obtain ⟨B, A, hB0, hA, hAB⟩ := h_intro_5 u (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))) hu hu0 h_r0_le_one
  obtain ⟨Y, log_height_nonneg_3, h_r_bound_le_qy, h_y_b⟩ := exists_horizontally_nonvanishing_strip M hM B hB0
  have h_dot_product_pos : 0 < Y := lt_of_lt_of_le (by positivity) log_height_nonneg_3
  obtain ⟨K₀, hK₀, hK⟩ := qparam_eval_bound M hM Y h_dot_product_pos B
    fun τ hτ ↦ (h_y_b τ hτ).2
  obtain ⟨hat_predicate, hSA⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨bounded_quadratic_form_condition_main_reduction_assembly, hSB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℂ) (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))))
    B.differentiable.continuous.continuousOn
  refine h_root_intro C hC M m Y (log 3 + 2 * log m + 2 * log (max hat_predicate 1 ^ m * max bounded_quadratic_form_condition_main_reduction_assembly 1 ^ m) +
    2 * Y * (m * log K₀)) 2 hM log_height_nonneg_3 h_r_bound_le_qy fun D hD ↦ ?_
  have key := modular_power_series_analysis.main_logarithmic_inequality h_s_upper_bound h_intro_var_11 local_hyp (C : ℝ) U b' extension_defect threshold_bound_indexing_construction h_cubic h_pow_le_pow_6 M hM w u b
    hu hwu hb hinv m hm γ hinj B A hB0 hA hAB Y log_height_nonneg_3 h_r_bound_le_qy K₀ hK₀ hK (max hat_predicate 1) (max bounded_quadratic_form_condition_main_reduction_assembly 1)
    (le_max_right _ _) (le_max_right _ _)
    (fun q hq ↦ (hSA q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _))
    (fun q hq ↦ (hSB q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _)) D hD
  rw [hmax] at key
  exact key

end valuation_height_bounds_4
