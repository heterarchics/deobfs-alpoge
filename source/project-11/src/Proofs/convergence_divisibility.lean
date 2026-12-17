import Proofs.hensel_lift_structures
import Proofs.hensel_tower_growth
import Proofs.hensel_lift_coefficients
import Proofs.hensel_lifting_series
import Proofs.resultant_degree_bounds_2
import Proofs.hasse_deriv_taylor_degree
import Proofs.number_field_height_bounds
import Proofs.power_series_coeff_identities
import Proofs.hensel_lift_transcendence_2
import Proofs.degree_factorial_growth
import Proofs.lifted_polynomial_bounds

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.chain_of_boxes
open witt_vector_height_assembly.hensel_lift_transcendence witt_vector_height_assembly.step_finite_decomposition

theorem zero_has_integer_property : two_structure where
  integer := height_bound_scaling_lemma
  normalized_weyl_element := main_result_implication_chain_4
  simple := main_result_hensel_lift_transcendence
  evaluation_sum_endomorphism := hensel_lift_power_series_exists
  relation := monic_elimination_result_is_self
  height := main_result_32
  mono := submatrix_preservation_hensel_lift_transcendence_3
  curve_decomposition_on_zero_set := eqn_coeff_one_restated
  constraint_poly_hensel_lift_transcendence := extended_system_construction_main
  step := main_hypothesis_bundle_implication_hensel_lift_transcendence_3
  reduce_to_single_pivot := main_statement_hypotheses
  bound := factorial_growth_bound_holds

theorem main_convergence_result_convergence_divisibility (f_is_additive : fast_growing_hierarchy_witness) (gate : ∀ a, main_height_bound_statement_witt_vector_approximation_2 a (step_three a 8))
    (symbols : schanuel_height_assembly)
    (reduce_to_single_pivot : number_field_height_closure.step_down_property number_field_height_closure.step_down_property.large_bound_expr) (zero :
        number_field_height_closure.height_bound_trivial_case number_field_height_closure.b_times_b_plus_six_plus_one) :
    (∀ d n : ℕ, diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (hensel_lift_transcendence.tower_growth_bound_holds d n)) ∧ diophantine_approximation_height_bounds.diophantine_approximation_height_bound_2 :=
  gate_and_symbols_conclusion zero_has_integer_property f_is_additive gate symbols reduce_to_single_pivot zero number_field_height_closure.monotonicity_property_holds

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.chain_of_boxes
