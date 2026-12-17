module
public import Proofs.height_bound_degree_split
public import Proofs.field_extension_transfer
public import Proofs.algebraic_independence_bounding

@[expose] public section

namespace valuation_height_bounds_4.derivations_and_power_series_independence.algebraic_independence_bounding

def max_with_power_bound (m m' : ℕ) : ℕ := max m ((m' + 1) ^ (m' + 1))

def bound_via_function (w : ℕ → ℕ) (m : ℕ) : ℕ := max_with_power_bound m (w m)

end valuation_height_bounds_4.derivations_and_power_series_independence.algebraic_independence_bounding
