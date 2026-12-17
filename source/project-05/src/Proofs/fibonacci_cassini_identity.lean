module
public import Proofs.radical_abc_bound

public section

namespace valuation_height_bounds_4

private theorem fib_cassini_identity (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - Nat.fib (n + 1) * Nat.fib n - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

theorem fibonacci_lucas_identity_valuation_height_bounds_5_3 : fibonacci_lucas_identity_valuation_height_bounds_5_2 := fun n => by
  linear_combination 4 * fib_cassini_identity n

end valuation_height_bounds_4
