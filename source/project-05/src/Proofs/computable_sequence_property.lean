module
public import Proofs.transformed_k_property
public import Proofs.prime_factorization_decomposition
public import Proofs.pell_solution_bounds
public import Proofs.gap_log_count_bound
public import Proofs.radical_diophantine_bounds
public import Proofs.powerful_number_bounds
public import Proofs.cube_power_free_gaps
public import Proofs.computable_nat_functions

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 bounded_height_framework.squarefree_gap_density

theorem computable_sequence_satisfies_property_1 {K : ℕ → ℕ} (hK : abc_approximation_property_def K) :
    twin_prime_count_bound (bound_coefficient_K_j K) :=
  transformed_K_property hK every_n_is_square_times_cube_squarefree_gap_density_3 (gap_implies_log_count_theorem pell_module_instance) subpolynomial_growth_coprime_factors
    powerful_numbers_section_main

theorem computable_sequence_satisfies_property_2 {K : ℕ → ℕ} (hK : abc_approximation_property_def K) :
    bounded_gaps_property (bound_K_base K) :=
  transformed_K_property_alt hK conditional_bounded_gaps_equal_sums_powers_main_2

theorem computability_of_transformed_sequence {K : ℕ → ℕ} (hK : Computable K) :
    Computable (bound_coefficient_K_j K) :=
  computability_of_bound_coefficient_instance K hK

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
