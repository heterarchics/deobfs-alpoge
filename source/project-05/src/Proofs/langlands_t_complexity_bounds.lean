import Proofs.height_chain_transfer
import Proofs.height_complexity_chain
import Proofs.exponential_power_bound_2
import Proofs.transformed_function_lower_bound
import Proofs.triple_height_bound_chain
import Proofs.step_two_height_bound
import Proofs.polynomial_degree_bound
import Proofs.discriminant_height_chain
import Proofs.block_size_bounds
import Proofs.polynomial_sum_bounds
import Proofs.quadratic_form_bounds_2
import Proofs.squarefree_value_bounds
import Proofs.diophantine_approx_bound

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework

theorem complexity_upper_bound_height_bound_chain {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    nested_nat_function_composition combined_degree_bound_root_height_bounds_3 E.e_base_sequence block_size_eq (witt_approximation_core.shifted_composite_expr q) (witt_approximation_core.half_power_of_two q) (witt_approximation_core.bound_l q) d q t ≤
      diophantine_approximation_height_bounds.sub_fin_succ 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) :=
  bound_on_height_bound_chain conjecture_exponential_bound_main main_result_conjecture_implies_bound step_one_height_bound_height_bound_chain_2 step_two_height_bound_holds degree_bound_inequality_alias hq d t

theorem prime_bound_with_base_9 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    height_lower_bound_property_height_bound_framework_4 d q (1 / (t + 1)) (diophantine_approximation_height_bounds.sub_fin_succ 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) : ℕ) :=
  transfer_bound_to_explicit conjecture_exponential_bound_main main_result_conjecture_implies_bound step_one_height_bound_height_bound_chain_2 step_two_height_bound_holds degree_bound_inequality_alias monotone_in_threshold_height_bound_chain_3 hq d t (witt_approximation_core.height_lower_bound_existence_witt_approximation_core hq d t)

theorem prime_bound_with_base_3 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    height_lower_bound_property_height_bound_framework_4 d q (1 / (t + 1)) (diophantine_approximation_height_bounds.sub_fin_succ 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) : ℕ) :=
  diophantine_lower_bound_height_bound_chain conjecture_exponential_bound_main main_result_conjecture_implies_bound step_one_height_bound_height_bound_chain_2 degree_bound_inequality_alias monotone_in_threshold_height_bound_chain_3 quadratic_bound_bundle fourth_power_bound_proof height_bound_with_conditions_result
    (tower_data_probabilistic_independence_bounds.structure_relation hilbert_nullstellensatz_core.field_extension_data.trivial_implication_wrapper tower_data_probabilistic_independence_bounds.opaque_main_theorem_diophantine_complexity_bounds tower_data_probabilistic_independence_bounds.bounded_height_conjecture_implication) hq d t

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
