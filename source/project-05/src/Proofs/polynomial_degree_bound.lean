import Proofs.exponential_bound_height_chain

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework

namespace transformed_function_closed_form

theorem closed_form_polynomial_and_sum_bounds (q t : ℕ) : transformed_function_qt q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [transformed_function_qt, s_q_t_bound, witt_approximation_core.shifted_composite_expr, witt_approximation_core.composite_expr_plus_2linear, witt_approximation_core.offset_q_plus_four, witt_approximation_core.linear_expr_3q_plus_16]
  ring

theorem six_q_poly_le_fifty_q_sq (q : ℕ) : 6 * (q + 1) * (7 * q + 41) ≤ 50 * (q + 6) ^ 2 := by
  nlinarith [Nat.zero_le q]

end transformed_function_closed_form

theorem degree_bound_inequality_alias : transformed_function_closed_form := by
  intro d q t
  have h1 := transformed_function_closed_form.six_q_poly_le_fifty_q_sq q
  have h2 : (t + 1) * (6 * (q + 1) * (7 * q + 41)) ≤ (t + 1) * (50 * (q + 6) ^ 2) :=
    Nat.mul_le_mul_left _ h1
  have h3 : q + 300 ≤ 50 * (q + 6) ^ 2 := by nlinarith [Nat.zero_le q]
  rw [sum_d_q_helper, transformed_function_closed_form.closed_form_polynomial_and_sum_bounds]
  nlinarith [h2, h3]

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
