import Proofs.ackermann_growth_bounds_7

namespace bounded_height_framework_2.gaussian_theta_transformations

open height_discriminant_degree_bounds

private theorem ackermann_four_recurrence (n : ℕ) : ack 4 (n + 1) = 2 ^ (ack 4 n + 3) - 3 := by
  rw [show ack 4 (n + 1) = ack 3 (ack 4 n) from ack_succ_succ 3 n, ack_three]

private theorem ackermann_four_lower_bound_two_pow (n : ℕ) : 2 ^ n ≤ ack 4 n := by
  induction n with
  | zero =>
    rw [show ack 4 0 = ack 3 1 from ack_succ_zero 3, ack_three]
    norm_num
  | succ n ih =>
    rw [ackermann_four_recurrence]
    have hn : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
    have h1 : 2 ^ n ≤ 2 ^ ack 4 n := Nat.pow_le_pow_right (by norm_num) (hn.trans ih)
    have h2 : 2 ^ (ack 4 n + 3) = 8 * 2 ^ ack 4 n := by ring
    have h3 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h4 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private theorem double_pow_le_ack4_plus_two (n : ℕ) : 2 ^ 2 ^ n ≤ ack 4 (n + 1) := by
  rw [ackermann_four_recurrence]
  have h1 : 2 ^ 2 ^ n ≤ 2 ^ ack 4 n := Nat.pow_le_pow_right (by norm_num) (ackermann_four_lower_bound_two_pow n)
  have h2 : 2 ^ (ack 4 n + 3) = 8 * 2 ^ ack 4 n := by ring
  have h4 : 1 ≤ 2 ^ 2 ^ n := Nat.one_le_two_pow
  omega

private theorem quadratic_le_two_pow_plus_four (g : ℕ) : g * g + 5 * g + 10 ≤ 2 ^ (g + 4) := by
  induction g with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (n + 1 + 4) = 2 * 2 ^ (n + 4) := by ring
    rw [h]
    nlinarith

private theorem factorial_le_pow_two_sq (g : ℕ) :
    (g + 2).factorial ≤ 2 ^ ((g + 2) * (g + 2)) := by
  calc (g + 2).factorial ≤ (g + 2) ^ (g + 2) := Nat.factorial_le_pow _
    _ ≤ (2 ^ (g + 2)) ^ (g + 2) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2 ^ ((g + 2) * (g + 2)) := (pow_mul _ _ _).symm

theorem scaled_opaque_le_holds : scaled_opaque_le_ackermann := by
  intro g
  unfold matrix_quadratic_forms_2.def_factorial_power_bound shifted_ackermann
  calc 4 * (2 ^ (g + 4) * (g + 2).factorial) = 2 ^ (g + 6) * (g + 2).factorial := by ring
    _ ≤ 2 ^ (g + 6) * 2 ^ ((g + 2) * (g + 2)) :=
      Nat.mul_le_mul_left _ (factorial_le_pow_two_sq g)
    _ = 2 ^ (g * g + 5 * g + 10) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ 2 ^ (g + 4) := Nat.pow_le_pow_right (by norm_num) (quadratic_le_two_pow_plus_four g)
    _ ≤ ack 4 (g + 5) := double_pow_le_ack4_plus_two (g + 4)

end bounded_height_framework_2.gaussian_theta_transformations

