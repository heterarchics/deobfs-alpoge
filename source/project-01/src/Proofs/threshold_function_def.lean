module
public import Proofs.divisor_valuation_covering_data
public import Proofs.iterated_power_growth_bound

@[expose] public section

namespace bounded_height_framework_2.V.height_bound_roth_theorem
open bounded_height_framework_2.distance_completeness

def threshold_function_def (b : ℕ) : ℕ := diophantine_approximation_height_bounds.is_scalar_tower_map 5 (10 ^ 16 * (b + 1) ^ 5)

def threshold_hypothesis_conjunction : Prop := estimate_with_error_G threshold_function_def ∧ simplified_dichotomy threshold_function_def

end bounded_height_framework_2.V.height_bound_roth_theorem
