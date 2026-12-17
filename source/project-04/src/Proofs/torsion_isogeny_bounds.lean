module
public import Proofs.modular_construction_holds

@[expose] public section

namespace valuation_height_bounds_4

theorem condition_implies_property_valuation_height_bounds_5 (c γ : ℕ) (hO : prime_polynomial_bound_statement c γ) :
    torsion_property_statement c γ :=
  existence_result_from_conditions c γ hO height_bound_from_small_prime_sums_instance height_bound_under_conditions_valuation_height_bounds_5_2

theorem condition_implies_property_with_extra (c γ : ℕ) (hO : prime_polynomial_bound_statement c γ)
    (hE : isogeny_degree_bound c γ) : isogeny_property_statement c γ :=
  stronger_existence_result c γ hO hE height_bound_conjecture_instance height_bound_from_small_prime_sums_instance
    height_bound_under_conditions_valuation_height_bounds_5_2 two_curve_height_bound_valuation_height_bounds_5_2 isogeny_from_large_prime_conditions
    analytic_to_algebraic_isogeny_conjecture_valuation_height_bounds_5_3

end valuation_height_bounds_4
