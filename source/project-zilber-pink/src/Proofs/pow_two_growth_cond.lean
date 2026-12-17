module
public import Proofs.power_growth_computability

@[expose] public section

namespace bounded_height_framework.height_bound_framework.witt_approximation_core

namespace nat_succ_pow_bound

theorem nat_succ_le_pow_two (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end nat_succ_pow_bound

theorem holds_witt_approximation_core_3 : nat_succ_pow_bound := by
  intro q
  have h := nat_succ_pow_bound.nat_succ_le_pow_two q
  unfold offset_q_plus_four linear_expr_3q_plus_16
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end bounded_height_framework.height_bound_framework.witt_approximation_core
