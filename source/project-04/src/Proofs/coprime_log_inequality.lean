module
public import Proofs.iterated_power_growth_bound

@[expose] public section

namespace diophantine_approximation_height_bounds

def forall_n_condition : Prop := ∀ n : ℕ, abc_inequality (1 / (n + 1)) (is_scalar_tower_map 3 (12 * n + 90) : ℕ)

def coprime_log_inequality_diophantine_approximation_height_bounds : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  78 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (radical_diophantine_approximation_height_bounds (a * b * c)) ≤ 12 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 78)

def bounded_valuation_extension_predicate : Prop := ∀ d t : ℕ, cone_small_valuation d (1 / (t + 1)) (is_scalar_tower_map 2 (2500 * 2 ^ d * (t + 2)) : ℕ)

end diophantine_approximation_height_bounds
