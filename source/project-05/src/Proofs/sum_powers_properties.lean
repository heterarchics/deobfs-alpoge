module
public import Proofs.root_separation_bound

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 bounded_height_framework.squarefree_gap_density

variable {T : ℕ → ℕ → ℕ}

theorem property_of_T_equal_sums_powers_main_2 (hT : height_lower_bound_property_def T) (h : root_bound_implies_separation) :
    root_separation_bound_property (exponential_bound_base_equal_sums_powers_main T) :=
  h T hT

theorem property_of_T_equal_sums_powers_main_3 (hT : height_lower_bound_property_def T) (h₁ : root_bound_implies_separation)
    (h₂ : polynomial_coefficient_bounds) (h₃ : rising_factorial_polynomial) :
    binomial_product_bound (factorial_shifted_bound T) :=
  h₃ h₂ _ (h₁ T hT)

theorem property_of_T_equal_sums_powers_main_4 (hT : height_lower_bound_property_def T) (h₁ : root_bound_implies_separation)
    (h₂ : polynomial_coefficient_bounds) (h₃ : rising_factorial_polynomial) (h₄ : high_multiplicity_part)
    (h₅ : fibonacci_basic_properties) (h₆ : product_bound_from_root_bound) :
    product_upper_bound_property (composed_quadratic_bound T) :=
  h₆ h₄ h₅ _ (property_of_T_equal_sums_powers_main_3 hT h₁ h₂ h₃)

theorem property_of_T_equal_sums_powers_main_5 (hT : height_lower_bound_property_def T) (h₁ : root_bound_implies_separation) (h₂ : radical_prime_factorization)
    (h₃ : abs_pow_bound) (h₄ : real_pow_decomposition) : separable_bunyakovsky_bound (composed_scaled_bound T) :=
  h₄ h₂ h₃ _ (h₁ T hT)

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
