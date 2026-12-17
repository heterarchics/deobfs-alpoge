module
public import Mathlib

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence

namespace algebraic_independence_bounding

def tower_double_exponential_extension_existence_and_growth_bounds (m : ℕ) : ℕ := (m + 2) ^ ((m + 2) ^ (m + 2))

theorem tower_double_exponential_lower_bound (m : ℕ) : m ≤ tower_double_exponential_extension_existence_and_growth_bounds m :=
  calc m ≤ m + 2 := by omega
    _ ≤ (m + 2) ^ ((m + 2) ^ (m + 2)) := Nat.le_self_pow (pow_pos (by omega) _).ne' _

def iterated_triple_apply (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (G (tower_double_exponential_extension_existence_and_growth_bounds m)))

def scaled_triple_apply (G : ℕ → ℕ) (m : ℕ) : ℕ := 8 * (m + 1) ^ 3 * (iterated_triple_apply G m + 1)

def combined_bound_extension_existence_and_growth_bounds (G : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (m d : ℕ) : ℕ :=
  4 * (m + 1) ^ 3 * (iterated_triple_apply G m + 1) * (C (scaled_triple_apply G m) d + (iterated_triple_apply G m + m + 2) ^ 2 * (d + 1))

def square_plus_two (g : ℕ) : ℕ := (g + 2) ^ 2

def sum_of_iterated_terms (G : ℕ → ℕ) (m : ℕ) : ℕ := G (scaled_triple_apply G m) + G (max (tower_double_exponential_extension_existence_and_growth_bounds m) (G (tower_double_exponential_extension_existence_and_growth_bounds m)))

end algebraic_independence_bounding

end valuation_height_bounds_4.derivations_and_power_series_independence
