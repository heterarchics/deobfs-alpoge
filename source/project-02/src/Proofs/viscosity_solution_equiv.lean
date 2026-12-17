import Proofs.cone_admissibility_approximation

namespace bounded_height_framework.main_multivariable_approximation

def second_deriv_axioms_imply_solution_concept_equivalence : Prop := second_derivative_axioms → equiv_two_solution_concepts

def solution_concept_equivalence_imply_mollifier_existence : Prop := equiv_two_solution_concepts → laplace_transform_lipschitz

def second_derivative_at_max : Prop := second_derivative_axioms → harmonic_polynomial_approx → mollified_subsolution_property

def second_deriv_axioms_imply_hessian_eigenvalue_bounds : Prop := second_derivative_axioms → hessian_eigenvalue_bounds

def weighted_homogeneous_main_theorem : Prop := second_derivative_axioms → circle_average_identities → laplace_transform_lipschitz → approximation_on_positive_measure_set

def subharmonic_jensen_bounds : Prop := second_derivative_axioms → circle_average_identities → laplace_transform_lipschitz → uniform_bound_on_negative_subsolution

def triple_implication_b_main_multivariable_approximation : Prop := second_derivative_axioms → bochner_inequality_main_multivariable_approximation_2 → bochner_inequality_with_compensation

def implication_chain_a_main_multivariable_approximation : Prop := cauchy_integral_torus → laplace_transform_lipschitz → cauchy_riemann_approximation

def prop_implication_chain_b_main_multivariable_approximation : Prop := second_derivative_axioms → bochner_inequality_with_compensation → cauchy_riemann_approximation → approximation_with_cutoff

def smooth_norm_properties : Prop := second_derivative_axioms → approximation_with_cutoff → compact_approximation

def prop_implication_chain_d_main_multivariable_approximation : Prop := second_derivative_axioms → cauchy_integral_torus → laplace_transform_lipschitz → compact_approximation → weighted_approximation

def prop_implication_chain_e_main_multivariable_approximation : Prop := second_derivative_axioms → circle_average_identities → real_to_complex_approximation

def prop_implication_chain_c_hahn_series_approximation : Prop := second_derivative_axioms → weight_bound_properties

def smooth_approximation_tools : Prop := second_derivative_axioms → cauchy_integral_torus → equiv_two_solution_concepts → weight_bound_properties → weighted_approximation → real_to_complex_approximation → gaussian_decay_holomorphic_function

def prop_implication_chain_h_main_multivariable_approximation : Prop := second_derivative_axioms → cauchy_integral_torus → equiv_two_solution_concepts → laplace_transform_lipschitz → mollified_subsolution_property → hessian_eigenvalue_bounds →
    approximation_on_positive_measure_set → uniform_bound_on_negative_subsolution → gaussian_decay_holomorphic_function → covering_approximation_property → ball_weighted_partition_consequence

def implicit_function_roots_2 : Prop := second_derivative_axioms → local_section_weighted_sum_bound

def prop_implication_chain_j_main_multivariable_approximation : Prop := second_derivative_axioms → cauchy_integral_torus → equiv_two_solution_concepts → weighted_approximation → root_continuation_monodromy → local_section_weighted_sum_bound →
    weight_function_comparison

def liouville_polynomial_growth : Prop := cauchy_integral_torus → root_continuation_monodromy → polynomial_divisibility_property_main_multivariable_approximation

def prop_implication_chain_l_main_multivariable_approximation : Prop := hessian_eigenvalue_bounds → ball_weighted_partition_consequence → partition_perturbation_invariance → root_continuation_monodromy → weight_function_comparison → linear_independence_property

def prop_implication_chain_m : Prop := cauchy_integral_torus → root_continuation_monodromy → weighted_bound_with_powers

def prop_implication_chain_n : Prop := linear_independence_property → weighted_bound_with_powers → polynomial_divisibility_property_main_multivariable_approximation → linear_independence_with_weighted_bound

def matrix_polynomial_tools : Prop := second_derivative_axioms → weight_bound_properties → cone_regularization_property → gauss_norm

def prop_c_cone_bound_implication_chain : Prop := second_derivative_axioms → circle_average_identities → weight_bound_properties → cone_regularization_property → bundled_prop_structure_with_evaluation_and_reduction

def prop_d_cone_bound_implication_chain : Prop := weight_bound_properties → bundled_prop_structure_with_evaluation_and_reduction → scaling_log_bound

def prop_implication_chain_p_main_multivariable_approximation : Prop := cone_regularization_property → analytic_vector_inverse → analytic_projection_factorization → cone_analytic_trivialization

def prop_g_main_multivariable_approximation : Prop := cauchy_integral_torus → weight_bound_properties → cone_regularization_property → bundled_prop_structure_with_evaluation_and_reduction → derivative_norm_integral_bound → scaling_log_bound → cone_analytic_trivialization
    → cone_approximation_existence

def prop_h_cone_bound_implication_chain : Prop := weight_bound_properties → derivative_norm_integral_bound → scaling_log_bound → analytic_extension_into_cone

def lift_preserves_property_c_ball_containment_transcendence : Prop := circle_average_identities → cone_regularization_property → analytic_real_to_complex_decomposition → logHeight_reduction

def gram_determinant : Prop := weight_bound_properties → cone_regularization_property → bundled_prop_structure_with_evaluation_and_reduction → admissible_potential_axioms

def hermitian_matrix_identities : Prop := weight_bound_properties → cone_regularization_property → bundled_prop_structure_with_evaluation_and_reduction → construction_data_structure_matrix_quadratic_forms

def hypothesis_chain_e_main_multivariable_approximation : Prop := second_derivative_axioms → weight_bound_properties → cone_positive_definite_log_bound

def prop_f_hypothesis_chain : Prop := second_derivative_axioms → circle_average_identities → weight_bound_properties → cone_regularization_property → bundled_prop_structure_with_evaluation_and_reduction → analytic_factorization_2 → construction_data_structure_matrix_quadratic_forms → cone_positive_definite_log_bound
    → cone_extension_bound_main_multivariable_approximation

def prop_g_hypothesis_chain : Prop := cone_regularization_property → reduction_problem_data

def divided_slopes_chain_rule : Prop := cone_regularization_property → reduction_problem_data → fiberwise_deformation

def circle_average_estimates : Prop := circle_average_identities → weight_bound_properties → cone_regularization_property → bundled_prop_structure_with_evaluation_and_reduction → reduction_problem_data → circle_average_bound_cone_bound_implication_chain

def complex_derivative_regularity : Prop := second_derivative_axioms → circle_average_identities → weight_bound_properties → analytic_real_to_complex_decomposition → cone_gauge_function_bound

def prop_n_hypothesis_chain : Prop := second_derivative_axioms → circle_average_identities → weight_bound_properties → cone_regularization_property → bundled_prop_structure_with_evaluation_and_reduction → logHeight_reduction → cone_extension_bound_main_multivariable_approximation →
    fiberwise_deformation → circle_average_bound_cone_bound_implication_chain → cone_exponential_average_bound_main_multivariable_approximation_2 → cone_gauge_function_bound → functional_lower_bound

def prop_o_hypothesis_chain : Prop := weight_bound_properties → scaling_log_bound → cone_analytic_trivialization → cone_approximation_existence → analytic_extension_into_cone → functional_lower_bound → pointwise_functional_bound

def prop_m2_hypothesis_chain : Prop := second_derivative_axioms → weight_bound_properties → cone_regularization_property → cone_approximation_property_main_multivariable_approximation

def prop_chain_a_implication : Prop := second_derivative_axioms → weight_bound_properties → cone_regularization_property → bundled_prop_structure_with_evaluation_and_reduction → admissible_potential_axioms → cone_approximation_property_main_multivariable_approximation → potential_envelope_existence

def potential_local_approximation_implication_chain : Prop := second_derivative_axioms → weight_bound_properties → cone_regularization_property → bundled_prop_structure_with_evaluation_and_reduction → admissible_potential_axioms → potential_envelope_existence → potential_local_approximation

def prop_chain_c_implication : Prop := second_derivative_axioms → weight_bound_properties → cone_regularization_property → bundled_prop_structure_with_evaluation_and_reduction → admissible_potential_axioms → potential_local_approximation → main_implication_framework →
    local_log_bound_on_cone

def prop_hypothesis_chain_p_implication : Prop := second_derivative_axioms → cauchy_integral_torus → weight_bound_properties → analytic_real_to_complex_decomposition → transcendence_height_bounds_2

def prop_chain_a_main_multivariable_approximation : Prop := weight_bound_properties → transcendence_height_bounds_2 → log_derivative_and_kernel_bounds

def circle_average_jensen_2 : Prop := second_derivative_axioms → circle_average_identities → weight_bound_properties → cone_regularization_property → product_eval_bound_on_cone

def prop_chain_f_implication : Prop := cauchy_integral_torus → weight_bound_properties → root_continuation_monodromy → gauss_norm → admissible_potential_axioms → pointwise_functional_bound →
    local_log_bound_on_cone → log_growth_bound_on_cone

end bounded_height_framework.main_multivariable_approximation
