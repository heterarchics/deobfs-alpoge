module
public import Proofs.coprime_factorization_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem at_two_diophantine_approximation_bounds_3 (s : ℝ) : binomial_tail_sum_diophantine_approximation_bounds_3 2 s = 3 * s ^ 2 - 2 * s ^ 3 := by
  simp only [binomial_tail_sum_diophantine_approximation_bounds_3, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose] <;> ring

theorem sqrt_bound_dimension_two_main_result : sqrt_bound_for_dim_two_via_height_condition := by
  intro d κ _ hadm
  obtain ⟨hκ, hd⟩ := hadm
  have h_nonneg_expression : 0 < κ := by linarith
  have hs0 : 0 < 1 / κ := by positivity
  have pfaffian_as_determinant_of_submatrix : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have hsk : 1 / κ * κ = 1 := one_div_mul_cancel h_nonneg_expression.ne'
  have h2 : 2 * (1 / κ) ^ 2 ≤ binomial_tail_sum_diophantine_approximation_bounds_3 2 (1 / κ) := by
    rw [at_two_diophantine_approximation_bounds_3]
    nlinarith [mul_nonneg (sq_nonneg (1 / κ)) (by linarith : (0 : ℝ) ≤ 1 - 2 * (1 / κ))]
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h3 : (d : ℝ) * (2 * (1 / κ) ^ 2) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h2 moller_character_formula) hd
  have h4 : 2 * (d : ℝ) ≤ κ ^ 2 := by
    have e1 : (1 / κ * κ) ^ 2 = 1 := by rw [hsk]; norm_num
    have e2 : (d : ℝ) * (2 * (1 / κ) ^ 2) * κ ^ 2 = 2 * d := by linear_combination (2 * (d : ℝ)) * e1
    calc 2 * (d : ℝ) = (d : ℝ) * (2 * (1 / κ) ^ 2) * κ ^ 2 := e2.symm
      _ ≤ 1 * κ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg κ)
      _ = κ ^ 2 := one_mul _
  calc Real.sqrt (2 * d) ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt h4
    _ = κ := Real.sqrt_sq h_nonneg_expression.le

end bounded_height_framework.diophantine_approximation_bounds_2
