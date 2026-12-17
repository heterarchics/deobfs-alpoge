module
public import Proofs.iterated_power_growth_bound

@[expose] public section

namespace diophantine_approximation_height_bounds

def diophantine_approximation_claim : Prop := ∀ n : ℕ, abc_inequality (1 / (n + 1)) (sub_fin_succ 3 (36 * n + 180) : ℕ)

def log_inequality_triple_bound : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  144 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (radical_diophantine_approximation_height_bounds (a * b * c)) ≤ 36 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 144)

end diophantine_approximation_height_bounds
