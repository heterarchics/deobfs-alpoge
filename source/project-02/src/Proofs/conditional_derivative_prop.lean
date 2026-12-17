module
public import Proofs.explicit_height_bound_coeff
public import Proofs.derivation_height_bounds

@[expose] public section

namespace valuation_height_bounds_3.derivation_height_main

def conditional_derivative_property : Prop := tensor_product_transcendence_degree → ∀ A B, height_upper_bound_statement A B →
  height_bound_single_point (fun g => 3 * A (basis_count_formula g)) fun g d => B (basis_count_formula g) d + A (basis_count_formula g) * basis_count_formula g * d

def power_derivative_property : Prop := ∀ A B, height_bound_single_point A B →
  height_bound_difference_derivation_height_main (fun g => A (basis_count_formula g) * basis_count_formula g ^ 4)
    fun g d => B (basis_count_formula g) d + A (basis_count_formula g) * basis_count_formula g ^ 5 * d

end valuation_height_bounds_3.derivation_height_main
