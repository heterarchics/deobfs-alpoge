import Proofs.exponential_bound_estimates

namespace bounded_height_framework_2.gaussian_theta_transformations

private theorem ack5_dominated_by_ack7 (n : ℕ) : 2 * ack 5 n ≤ ack 7 n := by
  have h : ack 2 (ack 5 n) < ack (max 2 5 + 2) n := ack_ack_lt_ack_max_add_two 2 5 n
  rw [ack_two] at h
  have : max 2 5 + 2 = 7 := rfl
  rw [this] at h
  omega

theorem bound_with_exponent_two_gaussian_theta_transformations_3 : bound_with_exponent_two_gaussian_theta_transformations_2 := by
  intro g
  have h_k_g_snd : matrix_quadratic_forms_2.g_function_bound g ≤ ack 5 (g + 5) := (matrix_quadratic_forms_2.ackermann_upper_bounds le_rfl).1 g
  change 2 * matrix_quadratic_forms_2.g_function_bound g ≤ ack 10 (g + 5)
  calc 2 * matrix_quadratic_forms_2.g_function_bound g ≤ 2 * ack 5 (g + 5) := Nat.mul_le_mul_left 2 h_k_g_snd
    _ ≤ ack 7 (g + 5) := ack5_dominated_by_ack7 _
    _ ≤ ack 10 (g + 5) := ack_mono_left _ (by decide)

end bounded_height_framework_2.gaussian_theta_transformations
