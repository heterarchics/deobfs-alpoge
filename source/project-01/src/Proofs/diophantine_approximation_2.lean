import Proofs.hensel_lift_structures
import Proofs.tower_height_bound
import Proofs.hensel_lift_matrix_reduction
import Proofs.height_monotonicity
import Proofs.hensel_lift_root
import Proofs.resultant_degree_bounds_2
import Proofs.taylor_trailing_degree
import Proofs.number_field_height_bound_2
import Proofs.power_series_coefficients
import Proofs.hensel_lift_polynomials
import Proofs.tower_growth_bounds
import Proofs.lifted_polynomial_construction

namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.chain_of_boxes
open bounded_height_framework_2.One bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3

theorem zero_has_integer_property : two_structure where
  integer := core_height_transfer_hensel_lift_main_2_3
  normalized_weyl_element := theorem_chain_four_conclusion
  simple := nonvanishing_derivative_extension_holds
  system_power_series := hensel_lift_power_series_root_hensel_lift_main_2_2
  relation := monic_elimination_result_is_self
  height := height_bound_evaluation_main
  mono := submatrix_height_monotonicity_hensel_lift_main_2_3
  curve_decomposition_on_zero_set := main_result_hensel_to_dichotomy
  rho_def := auxiliary_system_construction_holds
  step := main_theorem_53
  reduce_to_single_pivot := main_conjecture_tower_height_bound
  bound := factorial_growth_bound_holds

theorem diophantine_approximation_main_diophantine_approximation_3 (f_is_additive : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (gate : ∀ a, main_statement_part_three a (step_three a 8)) (symbols : schanuel_height_assembly)
    (reduce_to_single_pivot : step_down_property dual_extension_main_theorem.large_bound_expr) (zero : height_bound_property_algebraic_height_bounds_5_2 b_times_b_plus_six_plus_one) :
    (∀ d n : ℕ, diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (main_property_holds_unconditionally d n)) ∧ diophantine_approximation_height_bounds.diophantine_approximation_height_bound_2 :=
  singleton_case_consequence zero_has_integer_property f_is_additive gate symbols reduce_to_single_pivot zero monotonicity_property_holds

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.chain_of_boxes
