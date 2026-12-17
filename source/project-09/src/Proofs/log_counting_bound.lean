module
public import Proofs.homogeneous_system_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

theorem log_counting_bound_established : lift_growth_iteration := by
  intro n q m hm ext_implies_cohomological_dimension_growth_bound hmn
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.cast_zero, zero_div, zero_mul]
    positivity
  have h_abs_m_eq : (0 : ℝ) < m := by exact_mod_cast hm
  have q_ne_zero_x : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqn' : (q : ℝ) ≤ n := by exact_mod_cast ext_implies_cohomological_dimension_growth_bound
  have hmn' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have nonvanishing_log_representation : Real.log ((2 * n + 1) ^ (2 * n) * q ^ m : ℝ) =
      (2 * n : ℕ) * Real.log (2 * n + 1) + m * Real.log q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [nonvanishing_log_representation]
  push_cast
  have h1 : Real.log (2 * n + 1 : ℝ) ≤ 2 * n := by
    have := Real.log_le_sub_one_of_pos (x := 2 * (n : ℝ) + 1) (by positivity)
    linarith
  have h_coeff_eq_4 : 0 ≤ Real.log (2 * n + 1 : ℝ) := Real.log_nonneg (by linarith)
  have h2 : Real.log q ≤ n := by
    have := Real.log_le_sub_one_of_pos (x := (q : ℝ)) (by linarith)
    linarith
  have h2' : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg q_ne_zero_x
  have hx : (q : ℝ) / m ≤ n := by
    rw [div_le_iff₀ h_abs_m_eq]
    nlinarith
  have hxm : (q : ℝ) / m * m = q := div_mul_cancel₀ _ h_abs_m_eq.ne'
  have hsplit : (q : ℝ) / m * (2 * n * Real.log (2 * n + 1) + m * Real.log q) =
      (q : ℝ) / m * (2 * n) * Real.log (2 * n + 1) + (q : ℝ) / m * m * Real.log q := by ring
  rw [hsplit, hxm]
  have hA : (q : ℝ) / m * (2 * n) * Real.log (2 * n + 1) ≤ n * (2 * n) * (2 * n) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hx (by positivity)) h1 h_coeff_eq_4 (by positivity)
  have hB : (q : ℝ) * Real.log q ≤ n * n := mul_le_mul hqn' h2 h2' hn
  nlinarith [hn, sq_nonneg (n : ℝ)]

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
