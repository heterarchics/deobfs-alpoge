module
public import Proofs.iterated_power_growth_bound
public import Proofs.diophantine_height_bounds_3

@[expose] public section

namespace diophantine_approximation_height_bounds

def tower_exponential_height_bound : Prop := ∀ d n : ℕ,
  height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

end diophantine_approximation_height_bounds
