import Proofs.computable_nat_funcs
import Proofs.wronskian_diophantine_bound
import Proofs.bounded_height_growth
import Proofs.oracle_degree_bound_2
import Proofs.squarefree_value_density_4

namespace bounded_height_framework.height_bound_framework.witt_approximation_core

theorem height_lower_bound_existence_witt_approximation_core {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    height_lower_bound_property_height_bound_framework_4 d q (1 / (t + 1))
      (nested_nat_function_composition combined_degree_bound_root_height_bounds_3 E.e_base_sequence block_size_eq (shifted_composite_expr q) (half_power_of_two q) (bound_l q) d q t) :=
  diophantine_approximation_bound_height_bound_framework_4 finite_type_bound_property_for_base_sequence oracle_property_combined_degree_bound_relation (opaque_nat_function_identity q) hq d t

theorem uniform_sieve_bound_corollary : squarefree_value_density_3.uniform_sieve_bound_hypothesis := fun _ t hq =>
  ⟨_, Nat.cast_nonneg _, height_lower_bound_existence_witt_approximation_core hq 1 t⟩

theorem squarefree_value_upper_bound_corollary : valuation_height_bounds_4.squarefree_value_density.squarefree_value_upper_bound_statement := squarefree_value_density_3.base_matrix_property uniform_sieve_bound_corollary

theorem abc_conjecture_integer_polynomial_corollary : valuation_height_bounds_4.three_ideal_height_bound := squarefree_value_density_3.three_ideal_height_bound_as_theorem uniform_sieve_bound_corollary

theorem infinitely_many_squarefree_prime_values_corollary : valuation_height_bounds_4.squarefree_value_density.infinitely_many_squarefree_prime_values :=
  squarefree_value_density_3.uniform_sieve_bound_implies_squarefree_prime_values uniform_sieve_bound_corollary

theorem squarefree_count_asymptotic_corollary : valuation_height_bounds_4.squarefree_value_density.squarefree_count_asymptotic :=
  squarefree_value_density_3.uniform_sieve_bound_implies_squarefree_asymptotic uniform_sieve_bound_corollary

end bounded_height_framework.height_bound_framework.witt_approximation_core
