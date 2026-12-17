import Proofs.viscosity_solution_equiv
import Proofs.ideal_sheaf_implication_chain

open bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation

structure conjunction_bundle_main_implication_framework : Prop where
  second_derivative_axioms_2 : second_derivative_axioms
  circle_avg_identities : circle_average_identities
  cauchy_integral_torus_2 : cauchy_integral_torus
  equiv_solution_concepts : second_deriv_axioms_imply_solution_concept_equivalence
  mollified_function_value : solution_concept_equivalence_imply_mollifier_existence
  harmonic_approx : harmonic_polynomial_approx
  second_deriv_at_max : second_derivative_at_max
  second_deriv_hessian_bounds : second_deriv_axioms_imply_hessian_eigenvalue_bounds
  weighted_homogeneous_main : weighted_homogeneous_main_theorem
  subharmonic_jensen_bounds_2 : subharmonic_jensen_bounds
  bochner_inequality : bochner_inequality_main_multivariable_approximation_2
  h_triple_implication : triple_implication_b_main_multivariable_approximation
  chain_a_main : implication_chain_a_main_multivariable_approximation
  implication_chain_b : prop_implication_chain_b_main_multivariable_approximation
  smooth_norm_props : smooth_norm_properties
  weighted_approximation_2 : prop_implication_chain_d_main_multivariable_approximation
  prop_chain_e : prop_implication_chain_e_main_multivariable_approximation
  main_implication_2 : prop_implication_chain_f_main_multivariable_approximation
  smooth_approx_tools : smooth_approximation_tools
  covering_approximation_property_2 : covering_approximation_property
  prop_implication_main : prop_implication_chain_h_main_multivariable_approximation
  partition_perturbation_invariance_2 : partition_perturbation_invariance
  analytic_solution_set : root_continuation_monodromy
  analytic_continuation_imaginary_axis : implicit_function_roots_2
  implication_chain_j_2 : prop_implication_chain_j_main_multivariable_approximation
  liouville_growth : liouville_polynomial_growth
  main_implication_3 : prop_implication_chain_l_main_multivariable_approximation
  pointwise : prop_implication_chain_m
  lin_indep_weighted_bound : prop_implication_chain_n
  cone_reg_prop : cone_regularization_property
  dual_frame_valuation_extension_dual_height_bound_instances : matrix_polynomial_tools
  cone_bound_implication_2 : prop_c_cone_bound_implication_chain
  derivative_norm_bound : derivative_norm_integral_bound
  cone_bound_implication : prop_d_cone_bound_implication_chain
  analytic_inverse : analytic_vector_inverse
  idempotent : analytic_projection_factorization
  cone_trivialization : prop_implication_chain_p_main_multivariable_approximation
  prop_g_main_approx : prop_g_main_multivariable_approximation
  regular : prop_h_cone_bound_implication_chain
  h_real_complex_decomp : analytic_real_to_complex_decomposition
  analytic_factorization_3 : analytic_factorization_2
  cone_normalization : lift_preserves_property_c_main_multivariable_approximation
  gram_determinant_2 : gram_determinant
  transfer_structure_instance_solution_search_encoding : hermitian_matrix_identities
  cone_log_bound : hypothesis_chain_e_main_multivariable_approximation
  prop_f_hypothesis : prop_f_hypothesis_chain
  invert_coordinate : prop_g_hypothesis_chain
  families : divided_slopes_chain_rule
  circle_avg_estimates : circle_average_estimates
  cone_exp_avg_bound : cone_exponential_average_bound_main_multivariable_approximation_2
  deriv_regularity : complex_derivative_regularity
  prop_n_hypothesis : prop_n_hypothesis_chain
  discr_bound : prop_o_hypothesis_chain
  cone_approx_prop : prop_m2_hypothesis_chain
  chain_a_implication : prop_chain_a_implication
  local_approx_implication : potential_local_approximation_implication_chain
  extend : main_implication_framework
  prop_chain_c_implication_2 : prop_chain_c_implication
  h_chain_p_impl : prop_hypothesis_chain_p_implication
  bounding_function_f : prop_chain_a_main_multivariable_approximation
  circle_avg_jensen : circle_average_jensen_2
  prop_chain_implication : prop_chain_f_implication
  main_multivariable_approx : main_implication_main_multivariable_approximation
  scheme_covering_implication : existence_of_scheme_covering_main_multivariable_approximation_3
  ideal_generation_prop_2 : ideal_generation_property_main_multivariable_approximation
  ideal_gen_implies_sheaf_pullback : ideal_generation_implies_sheaf_pullback_main_multivariable_approximation_2
  covering_implication : scheme_covering_to_smooth_rings_implication
  cone_existence : cone_existence_for_smooth_main_multivariable_approximation_3
  birational : algebraic_elements_in_adjoin
  span_to_transcendence_basis_existence_main : matrix_shift_integrality
  h_spanning_implies : spanning_to_transcendence_data_implication
  structured_implies : structured_data_implies
  irred_poly_char : irreducible_polynomial_characterization
  bounded_lin_indep : irreducible_poly_to_bounded_lin_indep_implication
  analytic_solution_data : orderability_in_high_dim
  deriv_compat_2 : derivation_compatibility_with_analytic_ratio_main_multivariable_approximation_3
  bounded_ratio_impl : symbolic_dynamics_to_bounded_ratio_implication
  density_main_approx : density_of_nonvanishing_homomorphisms_main_multivariable_approximation_3
  lin_indep_from_norm : density_to_linear_independence_implication_main_multivariable_approximation_2
  main_implication_chain_e_2 : main_implication_chain_e
  cone_nonvanish : cone_nonvanishing_existence_from_ratio_bounds
  reduce_to_single_pivot : nonvanishing_implies_normalized
  chain_b : main_implication_chain_b_main_multivariable_approximation
  ideal_membership_implication_holds : main_implication_chain_c_main_multivariable_approximation
  homogeneous_polynomial_ideal_implication_holds : five_hypothesis_ideal_implication_prop

theorem birational_bundle_conclusion (s : conjunction_bundle_main_implication_framework) (h_nonempty_kahler : nonempty_kahler_differential_scheme_theory_2) :
    ideal_membership_implication ∧ homogeneous_nonvanishing_implies_witness := by
  have second_derivative_axioms_2 : second_derivative_axioms := s.second_derivative_axioms_2
  have circle_avg_identities : circle_average_identities := s.circle_avg_identities
  have cauchy_integral_torus_2 : cauchy_integral_torus := s.cauchy_integral_torus_2
  have equiv_solution_concepts : equiv_two_solution_concepts := s.equiv_solution_concepts second_derivative_axioms_2
  have mollified_function_value : laplace_transform_lipschitz := s.mollified_function_value equiv_solution_concepts
  have harmonic_approx : harmonic_polynomial_approx := s.harmonic_approx
  have second_deriv_at_max : mollified_subsolution_property := s.second_deriv_at_max second_derivative_axioms_2 harmonic_approx
  have second_deriv_hessian_bounds : hessian_eigenvalue_bounds := s.second_deriv_hessian_bounds second_derivative_axioms_2
  have weighted_homogeneous_main : approximation_on_positive_measure_set := s.weighted_homogeneous_main second_derivative_axioms_2 circle_avg_identities mollified_function_value
  have subharmonic_jensen_bounds_2 : uniform_bound_on_negative_subsolution := s.subharmonic_jensen_bounds_2 second_derivative_axioms_2 circle_avg_identities mollified_function_value
  have bochner_inequality : bochner_inequality_main_multivariable_approximation_2 := s.bochner_inequality
  have h_triple_implication : bochner_inequality_with_compensation := s.h_triple_implication second_derivative_axioms_2 bochner_inequality
  have chain_a_main : cauchy_riemann_approximation := s.chain_a_main cauchy_integral_torus_2 mollified_function_value
  have implication_chain_b : approximation_with_cutoff := s.implication_chain_b second_derivative_axioms_2 h_triple_implication chain_a_main
  have smooth_norm_props : compact_approximation := s.smooth_norm_props second_derivative_axioms_2 implication_chain_b
  have weighted_approximation_2 : weighted_approximation := s.weighted_approximation_2 second_derivative_axioms_2 cauchy_integral_torus_2 mollified_function_value smooth_norm_props
  have prop_chain_e : real_to_complex_approximation := s.prop_chain_e second_derivative_axioms_2 circle_avg_identities
  have main_implication_2 : weight_bound_properties := s.main_implication_2 second_derivative_axioms_2
  have smooth_approx_tools : gaussian_decay_holomorphic_function := s.smooth_approx_tools second_derivative_axioms_2 cauchy_integral_torus_2 equiv_solution_concepts main_implication_2 weighted_approximation_2 prop_chain_e
  have covering_approximation_property_2 : covering_approximation_property := s.covering_approximation_property_2
  have prop_implication_main : ball_weighted_partition_consequence := s.prop_implication_main second_derivative_axioms_2 cauchy_integral_torus_2 equiv_solution_concepts mollified_function_value second_deriv_at_max second_deriv_hessian_bounds
    weighted_homogeneous_main subharmonic_jensen_bounds_2 smooth_approx_tools covering_approximation_property_2
  have partition_perturbation_invariance_2 : partition_perturbation_invariance := s.partition_perturbation_invariance_2
  have analytic_solution_set : root_continuation_monodromy := s.analytic_solution_set
  have analytic_continuation_imaginary_axis : local_section_weighted_sum_bound := s.analytic_continuation_imaginary_axis second_derivative_axioms_2
  have implication_chain_j_2 : weight_function_comparison := s.implication_chain_j_2 second_derivative_axioms_2 cauchy_integral_torus_2 equiv_solution_concepts weighted_approximation_2 analytic_solution_set
    analytic_continuation_imaginary_axis
  have liouville_growth : polynomial_divisibility_property_main_multivariable_approximation := s.liouville_growth cauchy_integral_torus_2 analytic_solution_set
  have main_implication_3 : linear_independence_property := s.main_implication_3 second_deriv_hessian_bounds prop_implication_main partition_perturbation_invariance_2 analytic_solution_set
    implication_chain_j_2
  have pointwise : weighted_bound_with_powers := s.pointwise cauchy_integral_torus_2 analytic_solution_set
  have lin_indep_weighted_bound : linear_independence_with_weighted_bound := s.lin_indep_weighted_bound main_implication_3 pointwise liouville_growth
  have cone_reg_prop : cone_regularization_property := s.cone_reg_prop
  have dual_frame_valuation_extension_dual_height_bound_instances : gauss_norm := s.dual_frame_valuation_extension_dual_height_bound_instances second_derivative_axioms_2 main_implication_2 cone_reg_prop
  have cone_bound_implication_2 : differential_operator_axiom_holds := s.cone_bound_implication_2 second_derivative_axioms_2 circle_avg_identities main_implication_2 cone_reg_prop
  have derivative_norm_bound : derivative_norm_integral_bound := s.derivative_norm_bound
  have cone_bound_implication : scaling_log_bound := s.cone_bound_implication main_implication_2 cone_bound_implication_2
  have analytic_inverse : analytic_vector_inverse := s.analytic_inverse
  have idempotent : analytic_projection_factorization := s.idempotent
  have cone_trivialization : cone_analytic_trivialization := s.cone_trivialization cone_reg_prop analytic_inverse idempotent
  have prop_g_main_approx : cone_approximation_existence := s.prop_g_main_approx cauchy_integral_torus_2 main_implication_2 cone_reg_prop cone_bound_implication_2 derivative_norm_bound cone_bound_implication
    cone_trivialization
  have regular : integrality_condition_valuation_transcendence := s.regular main_implication_2 derivative_norm_bound cone_bound_implication
  have h_real_complex_decomp : analytic_real_to_complex_decomposition := s.h_real_complex_decomp
  have analytic_factorization_3 : analytic_factorization_2 := s.analytic_factorization_3
  have cone_normalization : logHeight_reduction := s.cone_normalization circle_avg_identities cone_reg_prop h_real_complex_decomp
  have gram_determinant_2 : admissible_potential_axioms := s.gram_determinant_2 main_implication_2 cone_reg_prop cone_bound_implication_2
  have transfer_structure_instance_solution_search_encoding : term_type_abbrev := s.transfer_structure_instance_solution_search_encoding main_implication_2 cone_reg_prop cone_bound_implication_2
  have cone_log_bound : cone_positive_definite_log_bound := s.cone_log_bound second_derivative_axioms_2 main_implication_2
  have prop_f_hypothesis : cone_extension_bound_main_multivariable_approximation := s.prop_f_hypothesis second_derivative_axioms_2 circle_avg_identities main_implication_2 cone_reg_prop cone_bound_implication_2 analytic_factorization_3 transfer_structure_instance_solution_search_encoding
    cone_log_bound
  have invert_coordinate : noether_normalization_data := s.invert_coordinate cone_reg_prop
  have families : fiberwise_deformation := s.families cone_reg_prop invert_coordinate
  have circle_avg_estimates : circle_average_bound_cone_bound_implication_chain := s.circle_avg_estimates circle_avg_identities main_implication_2 cone_reg_prop cone_bound_implication_2
    invert_coordinate
  have cone_exp_avg_bound : cone_exponential_average_bound_main_multivariable_approximation_2 := s.cone_exp_avg_bound
  have deriv_regularity : cone_gauge_function_bound := s.deriv_regularity second_derivative_axioms_2 circle_avg_identities main_implication_2 h_real_complex_decomp
  have prop_n_hypothesis : functional_lower_bound := s.prop_n_hypothesis second_derivative_axioms_2 circle_avg_identities main_implication_2 cone_reg_prop cone_bound_implication_2
    cone_normalization prop_f_hypothesis families circle_avg_estimates cone_exp_avg_bound deriv_regularity
  have discr_bound : disk_analytic_bound := s.discr_bound main_implication_2 cone_bound_implication cone_trivialization prop_g_main_approx regular prop_n_hypothesis
  have cone_approx_prop : cone_approximation_property_main_multivariable_approximation := s.cone_approx_prop second_derivative_axioms_2 main_implication_2 cone_reg_prop
  have chain_a_implication : potential_envelope_existence := s.chain_a_implication second_derivative_axioms_2 main_implication_2 cone_reg_prop cone_bound_implication_2 gram_determinant_2 cone_approx_prop
  have local_approx_implication : potential_local_approximation := s.local_approx_implication second_derivative_axioms_2 main_implication_2 cone_reg_prop cone_bound_implication_2 gram_determinant_2 chain_a_implication
  have extend : main_implication_framework := s.extend
  have prop_chain_c_implication_2 : local_log_bound_on_cone := s.prop_chain_c_implication_2 second_derivative_axioms_2 main_implication_2 cone_reg_prop cone_bound_implication_2 gram_determinant_2 local_approx_implication
    extend
  have h_chain_p_impl : transcendence_height_bounds_2 := s.h_chain_p_impl second_derivative_axioms_2 cauchy_integral_torus_2 main_implication_2 h_real_complex_decomp
  have bounding_function_f : log_derivative_and_kernel_bounds := s.bounding_function_f main_implication_2 h_chain_p_impl
  have circle_avg_jensen : product_eval_bound_on_cone := s.circle_avg_jensen second_derivative_axioms_2 circle_avg_identities main_implication_2 cone_reg_prop
  have prop_chain_implication : log_growth_bound_on_cone := s.prop_chain_implication cauchy_integral_torus_2 main_implication_2 analytic_solution_set dual_frame_valuation_extension_dual_height_bound_instances gram_determinant_2
    discr_bound prop_chain_c_implication_2
  have main_multivariable_approx : main_prop_multivariable := s.main_multivariable_approx main_implication_2 cone_reg_prop
  have scheme_covering_implication : existence_of_scheme_covering_main_multivariable_approximation_3 := s.scheme_covering_implication
  have ideal_generation_prop_2 : ideal_generation_property_main_multivariable_approximation := s.ideal_generation_prop_2
  have ideal_gen_implies_sheaf_pullback : ideal_sheaf_pullback_property := s.ideal_gen_implies_sheaf_pullback ideal_generation_prop_2
  have covering_implication : smooth_model_structure := s.covering_implication scheme_covering_implication ideal_gen_implies_sheaf_pullback
  have cone_existence : cone_existence_for_smooth_main_multivariable_approximation_3 := s.cone_existence
  have birational : algebraic_elements_in_adjoin := s.birational
  have span_to_transcendence_basis_existence_main : matrix_shift_integrality := s.span_to_transcendence_basis_existence_main
  have h_spanning_implies : existence_of_structured_transcendence_data := s.h_spanning_implies span_to_transcendence_basis_existence_main
  have structured_implies : structured_data_implies := s.structured_implies
  have irred_poly_char : irreducible_polynomial_characterization := s.irred_poly_char
  have bounded_lin_indep : bounded_linear_independence_degree := s.bounded_lin_indep irred_poly_char
  have analytic_solution_data : orderability_in_high_dim := s.analytic_solution_data
  have deriv_compat_2 : derivation_compatibility_with_analytic_ratio_main_multivariable_approximation_3 := s.deriv_compat_2
  have bounded_ratio_impl : bounded_ratio_of_polynomial_evaluations := s.bounded_ratio_impl analytic_solution_set
  have density_main_approx : density_of_nonvanishing_homomorphisms_main_multivariable_approximation_3 := s.density_main_approx
  have lin_indep_from_norm : linear_independence_from_norm_bound := s.lin_indep_from_norm density_main_approx
  have main_implication_chain_e_2 : nonvanishing_solution_existence := s.main_implication_chain_e_2 main_implication_2 analytic_solution_set analytic_solution_data deriv_compat_2
    bounded_ratio_impl
  have cone_nonvanish : degree_bound_implication := s.cone_nonvanish bounded_ratio_impl circle_avg_jensen
  have reduce_to_single_pivot : dual_extension_main_theorem := s.reduce_to_single_pivot lin_indep_from_norm
  have chain_b : cone_aeval_nonvanishing_implication := s.chain_b h_spanning_implies structured_implies
    bounded_lin_indep main_implication_chain_e_2 cone_nonvanish reduce_to_single_pivot prop_chain_implication lin_indep_weighted_bound
  have ideal_membership_implication_holds : ideal_membership_implication := s.ideal_membership_implication_holds h_nonempty_kahler covering_implication
    cone_existence birational bounding_function_f chain_b
  have homogeneous_polynomial_ideal_implication_holds : homogeneous_nonvanishing_implies_witness := s.homogeneous_polynomial_ideal_implication_holds h_nonempty_kahler covering_implication cone_existence
    birational main_multivariable_approx chain_b
  exact ⟨ideal_membership_implication_holds, homogeneous_polynomial_ideal_implication_holds⟩

end bounded_height_framework.main_multivariable_approximation
