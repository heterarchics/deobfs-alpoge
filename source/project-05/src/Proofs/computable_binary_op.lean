module
public import Proofs.height_bound_properties
public import Mathlib.Computability.Partrec

@[expose] public section

namespace bounded_height_framework.height_conjectures_and_cross_ratio.equal_sums_powers_main

def computable_partial_sum : Prop := ∀ B : ℕ → ℕ → ℕ, Computable₂ B → Computable₂ (explicit_bound_formula_height_bound_framework_5 B)

end bounded_height_framework.height_conjectures_and_cross_ratio.equal_sums_powers_main
