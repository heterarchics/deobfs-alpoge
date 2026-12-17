import Proofs.metric_sublattice_approximation
import Proofs.bilinear_form_box_bounds
import Proofs.bilinear_form_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

theorem main_result_bilinear_form_box_bounds (fiber_sum_bound_chart_section_projection : joint_deficiency_lower_bound) (h_prime_defect_nonneg : prime_defect_nonnegativity) (step : step_function_integration)
    (extension : embedding_preservation)
    (invariant : scalar_action_invariance) (lipschitz : lipschitz_bound_adelic) (indicator : linear_scaling_identity)
    (h_subadditivity : subadditivity_bound_bilinear_form_box_bounds_3)
    (classified_sets_in : modular_inequality_sub_sup_bilinear_form_box_bounds) (min_formula : step_function_properties_bilinear_form_box_bounds) (upper_set : bilinear_subadditivity_bilinear_form_box_bounds) (cross : bilinear_form_bound_bilinear_form_box_bounds)
    (bilinear_form_bounds_2 : bilinear_form_nonneg_bounded_bilinear_form_box_bounds) (triangle : bilinear_form_triangle_ineq_bilinear_form_box_bounds) (index : bilinear_form_submodular_bound)
    (sieve_bilinear_field : shear_matrix_determinant) (height : log_det_and_density_bounds) (reduction : local_height_difference) (power_param : logarithmic_degree_bound_for_configured_tuple)
    (prime_power_bound : diophantine_approximation_bound_bilinear_form_box_bounds_2) (level : existence_integer_interval_bound) : box_twist_holds_for_2000 := fun A =>
  { nonneg := by norm_num
    box := ⟨fiber_sum_bound_chart_section_projection A, h_prime_defect_nonneg A, step A, extension A⟩
    twist := ⟨invariant A, lipschitz A, indicator A, h_subadditivity A, classified_sets_in A, min_formula A, upper_set A, cross A⟩
    len := ⟨bilinear_form_bounds_2 A, triangle A, index A⟩
    def_X := ⟨sieve_bilinear_field A, @height A, @reduction A, @power_param A, @prime_power_bound A, @level A⟩ }

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
