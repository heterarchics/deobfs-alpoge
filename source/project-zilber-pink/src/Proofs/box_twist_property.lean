import Proofs.metric_scale_bounds
import Proofs.bilinear_form_box_bounds
import Proofs.bilinear_form_submodular_bounds
import Proofs.bilinear_form_box_bounds_2

namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

theorem main_result_58 (fiber_sum_bound_chart_section_projection : triangle_and_distance_bounds) (h_prime_defect_nonneg : subgroup_join_meet_bounds) (step : step_function_integration) (extension : embedding_preservation)
    (invariant : equivariance_condition_bilinear_form_box_bounds) (lipschitz : lipschitz_bound_adelic) (indicator : linear_scaling_identity) (h_subadditivity_2 : subadditivity_bound_bilinear_form_box_bounds_2)
    (classified_sets_in : lattice_parallelogram_inequality) (weight_formula_mid_range : step_approximation_property_bilinear_form_box_bounds) (zero_t : bilinear_subadditivity_bilinear_form_box_bounds) (cross : quadratic_form_bound_bilinear_form_box_bounds)
    (bilinear_form_bounds_2 : bilinear_form_nonneg_bounded_bilinear_form_box_bounds) (triangle : bilinear_form_triangle_ineq_bilinear_form_box_bounds) (index : bilinear_form_submodular_bound)
    (sieve_bilinear_field : shear_matrix_determinant) (height : log_det_and_density_bounds) (reduction : local_height_difference) (power_param : degree_log_bound_bilinear_form_box_bounds)
    (prime_power_bound : prime_power_distance_bound_bilinear_form_box_bounds) (level : step_function_existence) : box_twist_holds_for_2000 := fun A =>
  { nonneg := by norm_num
    box := ⟨fiber_sum_bound_chart_section_projection A, h_prime_defect_nonneg A, step A, extension A⟩
    twist := ⟨invariant A, lipschitz A, indicator A, h_subadditivity_2 A, classified_sets_in A, weight_formula_mid_range A, zero_t A, cross A⟩
    len := ⟨bilinear_form_bounds_2 A, triangle A, index A⟩
    base_structure_exists := ⟨sieve_bilinear_field A, @height A, @reduction A, @power_param A, @prime_power_bound A, @level A⟩ }

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
