import Proofs.weighted_sum_change_vars
import Proofs.teichmuller_witt_decomposition
import Proofs.witt_vector_ring_hom
import Proofs.witt_vector_adjoin_root
import Proofs.weight_filtration_properties_2
import Proofs.witt_vector_growth_bounds
import Proofs.derivative_decomposition
import Proofs.weight_set_multiplicative
import Proofs.poly_coeff_sum_bound
import Proofs.height_growth_lower_bounds

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem main_result_step_under_hypotheses (f_is_additive : fast_growing_hierarchy_witness) (growth_function_triple_bound : iterate_bound_on_shifted_value)
    (recursive_finset : algorithm_requirements_bundle)
    (h_main_implication_2 : conditional_implication_chain_prop) (wide : step_base_to_main) (seq_elem : height_bound_transfer_witt_vector_approximation_2)
    (polynomial_bound_implies_main : weight_preservation_step)
    (bounded_degree_polynomial_representation_height_integrality_etal : unit_equation_solvability) (root : step_teichmuller_lift) (trace : graph_property_transfer_first_to_second_number_field_approximation_and_witt_vectors_3)
    (bounded_coefficient_condition : graph_property_transfer_second_to_third_number_field_approximation_and_witt_vectors_3) (cover : trivial_solvability_from_unit) (lift_implies_growth_bound : universal_lift_implication_prop)
    (main_bound_established_for_degree : bounded_height_framework.adelic_transcendence_setup.multisorted_complexity_property witt_vector_submodule_bounds (power_of_two_bounds_2.lifted_function_power_of_two_bounds
        power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds))
    (pass : oracle_property number_field_height_witt.combined_degree_bound_number_field_height_witt)
    (clear : hensel_lifting_filtration.norm_extension_property) (elim : weighted_degree_support.resultant_weight_bound) (lifts :
        height_bound_main.numerical_bound_transfer)
    (a : ℕ) : lift_chain_structure (step_three a 7) (number_field_height_bound_witt_vector_approximation_2 a) :=
  main_conclusion_under_full_hypotheses ⟨f_is_additive, growth_function_triple_bound, recursive_finset, h_main_implication_2, wide, seq_elem, polynomial_bound_implies_main, bounded_degree_polynomial_representation_height_integrality_etal, root,
    trace, bounded_coefficient_condition, cover, lift_implies_growth_bound, teichmuller_lift_witt_vector_decomposition, main_result_witt_vector_approximation_2_2,
    separating_polynomial_system_existence_main, witt_vector_bounded_degree_existence_from_separation_and_transfer, witt_vector_main_result_placeholder, derivative_decomposition_main_theorem,
    secondary_theorem_uniform_decomposition_bound, main_result_instance_witt_vector_approximation_2, tertiary_theorem_statement_witt_vector_approximation_2_3⟩
    main_bound_established_for_degree pass clear elim lifts a

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
