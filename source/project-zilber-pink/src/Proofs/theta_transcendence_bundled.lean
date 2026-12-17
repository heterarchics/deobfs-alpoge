module
public import Proofs.jacobian_vanishing_ideal

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations

theorem theorem_base (hA : symplectic_action_well_definedness) (hM : positive_definite_integer_reduction_bound_gaussian_theta_transformations_2)
    (hD : symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_2) (hR : main_theorem_conjunction_gaussian_theta_transformations) : symplectic_uniform_bound_property :=
  hR hA hM hD

theorem theorem_variant (hA : symplectic_action_well_definedness)
    (theta_spanning : theta_spanning_property_gaussian_theta_transformations_2) (hS : theta_span_submodule) (hN : nonvanishing_of_period_matrix_gaussian_theta_transformations_2)
    (hT : theta_transform_main_implication_gaussian_theta_transformations_3) : theta_transform_conjecture :=
  hT hA theta_spanning hS hN

theorem theorem_extended (hA : symplectic_action_well_definedness) (hM : positive_definite_integer_reduction_bound_gaussian_theta_transformations_2)
    (hD : symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_2) (hR : main_theorem_conjunction_gaussian_theta_transformations) (h₁ : theta_spanning_property_gaussian_theta_transformations_2) (h₂ : theta_span_submodule)
    (h₃ : theta_product_formula_gaussian_theta_transformations) (h₄ : theta_summability_bound) (h₅ : intermediate_main_goal)
    (hT : symplectic_transformation_theta) (hP : final_assembly_gaussian_theta_transformations) : eventual_frame_membership_property :=
  hP hA (theorem_base hA hM hD hR) (h₅ h₁ h₂ h₃ h₄) hT

theorem theorem_full (hA : symplectic_action_well_definedness)
    (hM : positive_definite_integer_reduction_bound_gaussian_theta_transformations_2) (hD : symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_2) (hR : main_theorem_conjunction_gaussian_theta_transformations)
    (theta_spanning : theta_spanning_property_gaussian_theta_transformations_2) (theta_span_submodule_2 : theta_span_submodule) (hN : nonvanishing_of_period_matrix_gaussian_theta_transformations_2) (hT : theta_transform_main_implication_gaussian_theta_transformations_3)
    (hS : theta_local_analyticity) (h_nonvanishing_frame : existence_nonvanishing_frame_element_gaussian_theta_transformations_3)
    (h_symplectic_invariance : symplectic_invariance_of_nonvanishing_frame) (hF : main_result_from_symplectic_hypotheses) :
    frame_nonvanishing_property_gaussian_theta_transformations_2 :=
  hF hA (theorem_base hA hM hD hR) h_nonvanishing_frame
    (h_symplectic_invariance hA (theorem_variant hA theta_spanning theta_span_submodule_2 hN hT) hS)

theorem theorem_maximal (hA : symplectic_action_well_definedness) (hM : positive_definite_integer_reduction_bound_gaussian_theta_transformations_2)
    (hD : symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_2) (hR : main_theorem_conjunction_gaussian_theta_transformations) (theta_spanning : theta_spanning_property_gaussian_theta_transformations_2) (theta_span_submodule_2 : theta_span_submodule)
    (hN : nonvanishing_of_period_matrix_gaussian_theta_transformations_2) (hT : theta_transform_main_implication_gaussian_theta_transformations_3)
    (hS : theta_local_analyticity) (h_nonvanishing_frame : existence_nonvanishing_frame_element_gaussian_theta_transformations_3)
    (h_symplectic_invariance : symplectic_invariance_of_nonvanishing_frame) (hF : main_result_from_symplectic_hypotheses)
    (h_decay_bound_4 : uniform_exponential_decay_bound) (hC : decay_and_closure_from_symplectic_hypotheses) (hP : primality_from_theta_analyticity)
    (h_poly_ideal : nonzero_polynomial_in_ideal) (hG : generic_smoothness_property) (one_point_weighted_sum_probabilistic_independence_bounds : zero_locus_density_property)
    (hH : nonvanishing_locus_connected_gaussian_theta_transformations_2) (hL : bounded_holomorphic_extension)
    (combined_geometry_hyp : combined_geometry_hypotheses) (hI : local_parametrization_property_gaussian_theta_transformations) (gaussian_theta_hyp : main_conclusion_from_ten_hypotheses) :
    zero_locus_covering_property :=
  gaussian_theta_hyp (hP hS) h_poly_ideal
    (theorem_full hA hM hD hR theta_spanning theta_span_submodule_2 hN hT hS h_nonvanishing_frame h_symplectic_invariance hF) hS
    (hC hA (theorem_base hA hM hD hR)
      (theorem_variant hA theta_spanning theta_span_submodule_2 hN hT) hS h_decay_bound_4) hG one_point_weighted_sum_probabilistic_independence_bounds (combined_geometry_hyp hH hL) hI

theorem theorem_supplementary (hH : level_two_nonvanishing_gaussian_theta_transformations)
    (hO : level_two_nonvanishing_implies_divisible_level_nonvanishing) : nonvanishing_on_divisible_level :=
  hO hH

theorem theorem_final (hA : symplectic_action_well_definedness) (hM : positive_definite_integer_reduction_bound_gaussian_theta_transformations_2)
    (hD : symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_2) (hR : main_theorem_conjunction_gaussian_theta_transformations) (theta_spanning : theta_spanning_property_gaussian_theta_transformations_2) (theta_span_submodule_2 : theta_span_submodule)
    (hN : nonvanishing_of_period_matrix_gaussian_theta_transformations_2) (hT : theta_transform_main_implication_gaussian_theta_transformations_3)
    (hS : theta_local_analyticity) (h_nonvanishing_frame : existence_nonvanishing_frame_element_gaussian_theta_transformations_3)
    (h_symplectic_invariance : symplectic_invariance_of_nonvanishing_frame) (hF : main_result_from_symplectic_hypotheses)
    (h_decay_bound_4 : uniform_exponential_decay_bound) (h_level2_nonvanishing : level_two_nonvanishing_gaussian_theta_transformations) (formally_smooth_2 : local_smoothness_prop)
    (nonvanishing_jac : nonvanishing_jacobian_prop) (one_point_weighted_sum_probabilistic_independence_bounds : main_implication_1_gaussian_theta_transformations)
    (hBC : main_implication_2_gaussian_theta_transformations) (h_matrix_action : smoothness_implies_primality)
    (h_gaussian_implies : ideal_generation_prop) (hG : generic_smoothness_property)
    (h_density_property : zero_locus_density_property) (hH : nonvanishing_locus_connected_gaussian_theta_transformations_2)
    (hL : bounded_holomorphic_extension) (combined_geometry_hyp : combined_geometry_hypotheses) (hI : local_parametrization_property_gaussian_theta_transformations)
    (gaussian_theta_hyp : main_implication_3_gaussian_theta_transformations) : zero_locus_membership_prop :=
  gaussian_theta_hyp (h_matrix_action formally_smooth_2) h_gaussian_implies
    (theorem_full hA hM hD hR theta_spanning theta_span_submodule_2 hN hT hS h_nonvanishing_frame h_symplectic_invariance hF)
    (one_point_weighted_sum_probabilistic_independence_bounds hA (theorem_base hA hM hD hR)
      (theorem_variant hA theta_spanning theta_span_submodule_2 hN hT) formally_smooth_2 nonvanishing_jac) hS formally_smooth_2
    (hBC hA (theorem_base hA hM hD hR)
      (theorem_variant hA theta_spanning theta_span_submodule_2 hN hT) formally_smooth_2 h_decay_bound_4 h_level2_nonvanishing)
    hG h_density_property (combined_geometry_hyp hH hL) hI

end bounded_height_framework.gaussian_theta_transformations
