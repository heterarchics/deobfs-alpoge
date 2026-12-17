module
public import Proofs.bounded_growth_k
public import Proofs.unique_power_sum
public import Proofs.fermat_coprime_reduction
public import Proofs.fermat_radical_exponent_bound
public import Proofs.common_factor_decomposition
public import Proofs.nontrivial_power_sums
public import Proofs.coprime_power_gcd
public import Proofs.radical_power_bound
public import Proofs.fermat_uniqueness_theorem
public import Proofs.primitive_recursive_triple

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4

theorem computable_bound_under_growth_and_n_conditions {K : ℕ → ℕ} {κ C : ℕ} (hK : abc_approximation_property_def K)
    (hN : bounded_coefficient_property_valuation_height_bounds_5 4 κ C) : unique_sum_of_powers_equal_sums_powers_main (threshold_bound_formula_equal_sums_powers_main (K 0) κ C) :=
  bounded_growth_from_K fermat_coprime_reduction_equal_sums_powers_main_2 main_result_140 main_common_factor_decomposition_result
    nontrivial_power_sum_main_result gcd_of_signed_powers_is_one_equal_sums_powers_main_2 no_large_n_under_conditions_main main_uniqueness_theorem_equal_sums_powers_main_3 hK hN

theorem computable_bound_variant {K : ℕ → ℕ} {κ C : ℕ} (hK : abc_approximation_property_def K)
    (hN : bounded_coefficient_property_valuation_height_bounds_5 4 κ C) : bounded_height_framework.squarefree_gap_density.unique_sum_of_powers_squarefree_gap_density :=
  ⟨_, computable_bound_under_growth_and_n_conditions hK hN⟩

theorem computable_triple_predicate_equal_sums_powers_main_3 :
    Computable fun p : ℕ × ℕ × ℕ => threshold_bound_formula_equal_sums_powers_main p.1 p.2.1 p.2.2 :=
  computable_triple_predicate_equal_sums_powers_main_2

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
