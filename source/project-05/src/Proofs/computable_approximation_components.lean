module
public import Proofs.sum_powers_properties
public import Proofs.prime_factorization_bound
public import Proofs.fibonacci_radical_bounds_2
public import Proofs.radical_prime_factorization
public import Proofs.root_bound_separation
public import Proofs.coefficient_falling_factorial
public import Proofs.rising_factorial_separable
public import Proofs.radical_product_bound
public import Proofs.abs_pow_bound
public import Proofs.bunyakovski_real_power
public import Proofs.computable_nat_functions_2

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 bounded_height_framework.squarefree_gap_density

variable {T : ℕ → ℕ → ℕ}

theorem root_separation_bound_from_approximation_property (hT : height_lower_bound_property_def T) : root_separation_bound_property (exponential_bound_base_equal_sums_powers_main T) :=
  property_of_T_equal_sums_powers_main_2 hT main_result_118

theorem computable_second_component (hT : height_lower_bound_property_def T) :
    binomial_product_bound (factorial_shifted_bound T) :=
  property_of_T_equal_sums_powers_main_3 hT main_result_118 coeff_bound_main factorial_coefficient_root_bound_main

theorem computable_third_component (hT : height_lower_bound_property_def T) :
    product_upper_bound_property (composed_quadratic_bound T) :=
  property_of_T_equal_sums_powers_main_4 hT main_result_118 coeff_bound_main factorial_coefficient_root_bound_main
    largest_prime_factor_sq_bound_squarefree_gap_density_2 product_bound_valuation_height_bounds_5 main_theorem_product_bound_from_root_bound

theorem computable_fourth_component (hT : height_lower_bound_property_def T) : separable_bunyakovsky_bound (composed_scaled_bound T) :=
  property_of_T_equal_sums_powers_main_5 hT main_result_118 radical_product_bound_squarefree_gap_density_2 restates_abs_pow_bound bunyakovsky_property_equal_sums_powers_main_2

theorem all_components_computable (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => exponential_bound_base_equal_sums_powers_main T x.1 x.2.1 x.2.2) ∧
      Computable₂ (factorial_shifted_bound T) ∧ Computable₂ (composed_quadratic_bound T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => composed_scaled_bound T x.1 x.2.1 x.2.2) :=
  computable_namespace_instance_equal_sums_powers_main T hT

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
