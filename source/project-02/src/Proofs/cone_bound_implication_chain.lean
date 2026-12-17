import Proofs.potential_envelope_approximation

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

def prop_a_weight_bound_to_norm_equivalence : Prop := weight_bound_properties → cone_regularization_property → regularity_conditions

def matrix_polynomial_tools : Prop := second_derivative_axioms → weight_bound_properties → cone_regularization_property → regularity_conditions → gauss_norm

def prop_c_cone_bound_implication_chain : Prop := second_derivative_axioms → circle_average_identities → weight_bound_properties → cone_regularization_property → bundled_prop_structure_with_evaluation_and_reduction

def prop_d_cone_bound_implication_chain : Prop := weight_bound_properties → bundled_prop_structure_with_evaluation_and_reduction → scaling_log_bound

def prop_e_cone_bound_implication_chain : Prop := analytic_vector_inverse → analytic_projection_factorization → scaling_limit_existence

def prop_f_cone_bound_implication_chain : Prop := cone_regularization_property → regularity_conditions → limit_closure_of_admissible

def prop_g_main_multivariable_approximation : Prop := cauchy_integral_torus → weight_bound_properties → cone_regularization_property → derivative_norm_integral_bound → regularity_conditions → bundled_prop_structure_with_evaluation_and_reduction → scaling_log_bound →
    scaling_limit_existence → limit_closure_of_admissible → cone_approximation_existence

def prop_h_cone_bound_implication_chain : Prop := weight_bound_properties → derivative_norm_integral_bound → scaling_log_bound → analytic_extension_into_cone

def hermitian_matrix_identities : Prop := weight_bound_properties → cone_regularization_property → regularity_conditions → bundled_prop_structure_with_evaluation_and_reduction → construction_data_structure_matrix_quadratic_forms

def prop_j_ten_hypotheses_to_uniform_integral_bound : Prop := second_derivative_axioms → circle_average_identities → weight_bound_properties → cone_regularization_property → analytic_factorization_2 → cone_positive_definite_log_bound → regularity_conditions → bundled_prop_structure_with_evaluation_and_reduction →
    construction_data_structure_matrix_quadratic_forms → uniform_integral_bound

def prop_k_cone_bound_implication_chain : Prop := cone_regularization_property → local_extension_map

def divided_slopes_chain_rule : Prop := local_extension_map → fiberwise_deformation

def circle_average_estimates : Prop := circle_average_identities → weight_bound_properties → cone_regularization_property → bundled_prop_structure_with_evaluation_and_reduction → circle_average_bound_cone_bound_implication_chain

def prop_n_hypothesis_chain : Prop := second_derivative_axioms → circle_average_identities → weight_bound_properties → cone_regularization_property → logHeight_reduction → cone_exponential_average_bound_main_multivariable_approximation_2 →
    cone_gauge_function_bound → regularity_conditions → bundled_prop_structure_with_evaluation_and_reduction → exponential_twist_preservation → uniform_integral_bound → fiberwise_deformation → circle_average_bound_cone_bound_implication_chain →
    functional_lower_bound

def prop_o_hypothesis_chain : Prop := weight_bound_properties → cone_analytic_trivialization → scaling_log_bound → scaling_limit_existence → cone_approximation_existence → analytic_extension_into_cone → functional_lower_bound →
    pointwise_functional_bound

def gram_determinant : Prop := weight_bound_properties → cone_regularization_property → regularity_conditions → bundled_prop_structure_with_evaluation_and_reduction → admissible_potential_axioms

def prop_chain_a_implication : Prop := second_derivative_axioms → weight_bound_properties → cone_regularization_property → cone_approximation_property_main_multivariable_approximation → bundled_prop_structure_with_evaluation_and_reduction → admissible_potential_axioms → potential_envelope_existence

def potential_local_approximation_implication_chain : Prop := second_derivative_axioms → weight_bound_properties → cone_regularization_property → bundled_prop_structure_with_evaluation_and_reduction → admissible_potential_axioms → potential_envelope_existence → potential_local_approximation

def prop_chain_c_implication : Prop := second_derivative_axioms → weight_bound_properties → cone_regularization_property → main_implication_framework → bundled_prop_structure_with_evaluation_and_reduction → admissible_potential_axioms → potential_local_approximation →
    local_log_bound_on_cone

def prop_chain_a_main_multivariable_approximation : Prop := weight_bound_properties → cone_regularization_property → log_derivative_and_kernel_bounds

def circle_average_jensen_2 : Prop := second_derivative_axioms → circle_average_identities → weight_bound_properties → regularity_conditions → product_eval_bound_on_cone

def prop_chain_f_implication : Prop := cauchy_integral_torus → weight_bound_properties → root_continuation_monodromy → regularity_conditions → gauss_norm → admissible_potential_axioms →
    pointwise_functional_bound → local_log_bound_on_cone → log_growth_bound_on_cone

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
