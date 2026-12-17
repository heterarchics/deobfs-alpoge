module
public import Proofs.explicit_height_bound_coeff
public import Proofs.derivation_height_bounds

@[expose] public section

namespace valuation_height_bounds_4.derivation_height_main

def conditional_derivative_property : Prop := tensor_product_transcendence_degree → ∀ A B, height_upper_bound_statement A B →
  height_bound_single_point (fun g => 3 * A (explicit_height_bound_coeff g)) fun g d => B (explicit_height_bound_coeff g) d + A (explicit_height_bound_coeff g) * explicit_height_bound_coeff g * d

def power_derivative_property : Prop := ∀ A B, height_bound_single_point A B →
  height_bound_difference_derivation_height_main (fun g => A (explicit_height_bound_coeff g) * explicit_height_bound_coeff g ^ 4)
    fun g d => B (explicit_height_bound_coeff g) d + A (explicit_height_bound_coeff g) * explicit_height_bound_coeff g ^ 5 * d

end valuation_height_bounds_4.derivation_height_main
