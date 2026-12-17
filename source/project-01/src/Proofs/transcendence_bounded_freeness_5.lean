module
public import Proofs.theta_transcendence_bundled
public import Proofs.character_variety_prime_ideal

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem main_theorem_30 (hA : symplectic_action_well_definedness) (hM : positive_definite_integer_reduction_bound_gaussian_theta_transformations_2)
    (hD : symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_2) (hR : main_theorem_conjunction_gaussian_theta_transformations) (theta_spanning : theta_spanning_property_gaussian_theta_transformations_2)
    (theta_span_submodule_2 : theta_span_submodule) (hN : nonvanishing_of_period_matrix_gaussian_theta_transformations_2) (hT : theta_transform_main_implication_gaussian_theta_transformations_3)
    (hS : theta_local_analyticity) (h_nonvanishing_frame : existence_nonvanishing_frame_element_gaussian_theta_transformations_3)
    (h_symplectic_invariance : symplectic_invariance_of_nonvanishing_frame) (hF : main_result_from_symplectic_hypotheses)
    (h_decay_bound : uniform_exponential_decay_bound) (h_smooth_perturbation : smooth_perturbation_property) (theta_transform_law : theta_transformation_law_with_frames_gaussian_theta_transformations_2)
    (hJC : hypothesis_chain_a_gaussian_theta_transformations) (hJP : prime_from_smoothness_gaussian_theta_transformations_3) (h_weighted_bound_5 : weighted_homogeneous_independence_bound_gaussian_theta_transformations_3)
    (h_conjecture_relation : relation_from_conjecture) (hG : generic_smoothness_property)
    (h_density_property : zero_locus_density_property) (hH : nonvanishing_locus_connected_gaussian_theta_transformations_2)
    (hL : bounded_holomorphic_extension) (combined_geometry_hyp : combined_geometry_hypotheses) (hI : local_parametrization_property_gaussian_theta_transformations)
    (gaussian_theta_hyp : hypothesis_chain_b_gaussian_theta_transformations) : zero_locus_membership_condition_gaussian_theta_transformations :=
  gaussian_theta_hyp (hJP hS h_smooth_perturbation) (h_conjecture_relation h_weighted_bound_5)
    (theorem_full hA hM hD hR theta_spanning theta_span_submodule_2 hN hT hS h_nonvanishing_frame h_symplectic_invariance hF) hS h_smooth_perturbation
    (hJC hA (theorem_base hA hM hD hR) theta_transform_law hS h_smooth_perturbation h_decay_bound) hG h_density_property (combined_geometry_hyp hH hL) hI

theorem corollary_2 (left_kernel_of_one_minus_eps : zero_locus_membership_condition_gaussian_theta_transformations) (hH : level_two_nonvanishing_gaussian_theta_transformations)
    (hC : level_two_nonvanishing_implies_divisible_level_nonvanishing) (hO : hypothesis_chain_c_gaussian_theta_transformations) : frame_nonvanishing_property_gaussian_theta_transformations_3 :=
  hO left_kernel_of_one_minus_eps (theorem_supplementary hH hC)

end bounded_height_framework_2.gaussian_theta_transformations
