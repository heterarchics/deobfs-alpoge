module
public import Proofs.fermat_power_sum_uniqueness

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4

theorem bounded_growth_from_K (h₁ : fermat_coprime_reduction_equal_sums_powers_main_3) (h₂ : radical_and_fermat_bounds)
    (h₃ : common_factor_decomposition) (h₄ : four_integer_vector_property) (h₅ : prime_divides_power)
    (h₆ : no_large_n_under_conditions) (h₇ : fermat_type_no_solution) {K : ℕ → ℕ} {κ C : ℕ}
    (hK : abc_approximation_property_def K) (hN : bounded_coefficient_property_valuation_height_bounds_5 4 κ C) :
    unique_sum_of_powers_equal_sums_powers_main (threshold_bound_formula_equal_sums_powers_main (K 0) κ C) :=
  h₇ h₁ h₂ h₃ h₄ h₅ h₆ K κ C hK hN

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
