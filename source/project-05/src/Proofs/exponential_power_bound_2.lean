import Proofs.exponential_bound_height_chain

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition

private theorem power_of_four_le_power_of_two {k n : ℕ} (h : 2 * k ≤ n) :
    2 * (4 ^ k - 1) ≤ 2 ^ (n + 1) := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have hle : 2 ^ (2 * k) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  rw [pow_succ]
  omega

theorem conjecture_exponential_bound_main : conjecture_exponential_bound := by
  intro d q t _
  unfold iterated_function_qt sum_d_q_helper height_bound_framework.witt_approximation_core.half_power_of_two height_bound_framework.witt_approximation_core.offset_q_plus_four
  calc 2 * (4 ^ ((transformed_function_qt q t + (q + 4) + 1) / 2) - 1)
      ≤ 2 ^ (transformed_function_qt q t + q + 5 + 1) := power_of_four_le_power_of_two (by omega)
    _ ≤ 2 ^ (d + q + transformed_function_qt q t + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
