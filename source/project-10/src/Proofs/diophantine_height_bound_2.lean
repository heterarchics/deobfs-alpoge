module
public import Proofs.iterated_power_growth_bound
public import Proofs.diophantine_height_bounds

@[expose] public section

namespace diophantine_approximation_height_bounds

def diophantine_approximation_height_bound_diophantine_approximation_height_bounds : Prop := ∀ d n : ℕ, height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (sub_fin_succ (100 * (d + 1)) (d + n) : ℕ)

end diophantine_approximation_height_bounds
