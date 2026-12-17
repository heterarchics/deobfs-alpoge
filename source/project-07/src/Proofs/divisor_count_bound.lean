module
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry

def divisor_bound_exponent_pair_correlation_hypotheses (n : ℕ) : ℕ := (4 * n + 5) ^ 2 ^ (2 * n + 2)

def prime_power_epsilon_bounds : Prop := ∀ n s : ℕ, 1 ≤ s →
  (s.divisors.card : ℝ) ≤ divisor_bound_exponent_pair_correlation_hypotheses n * (s : ℝ) ^ (1 / (2 * n + 2) : ℝ)

end bounded_height_framework.divisor_bound_lattice_geometry
