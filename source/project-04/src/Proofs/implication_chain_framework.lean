import Proofs.weighted_integral_bounds

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework
open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

structure full_closure_properties_bundle : Prop where
  complex_hessian_quadratic_form_main_multivariable_approximation : second_derivative_axioms
  V_smoothness_transfer : cauchy_integral_torus
  first : directional_derivative_properties
  second : second_order_derivative_properties

structure extended_prop_structure_with_germ_mass_form : Prop extends full_closure_properties_bundle where
  germ : manifold_axiom_holds_main_implication_framework
  mass : measure_axiom_holds
  form : differential_operator_axiom_holds

def first_implies_second : Prop := directional_derivative_properties → second_order_derivative_properties

def base_implies_chain_a_main_implication_framework_2 : Prop := full_closure_properties_bundle → bochner_inequality_with_compensation → global_integral_inequality

def base_implies_chain_b : Prop := full_closure_properties_bundle → global_integral_inequality → open_set_integral_inequality

def base_implies_target_a : Prop := full_closure_properties_bundle → langlands_T_sequence_bounds

def base_implies_chain_c : Prop := full_closure_properties_bundle → langlands_T_sequence_bounds → refined_bump_function_existence

def base_implies_target_b : Prop := full_closure_properties_bundle → divisor_tree_data

def base_implies_target_c_2 : Prop := full_closure_properties_bundle → log_smoothness_and_hessian

def base_implies_target_d : Prop := full_closure_properties_bundle → main_sieve_estimate

def base_implies_target_e : Prop := full_closure_properties_bundle → polynomial_nonvanishing_decomposition

def inner_product_norm : Prop := full_closure_properties_bundle → pointwise_norm_inequality

def base_implies_germ : Prop := full_closure_properties_bundle → manifold_axiom_holds_main_implication_framework

def manifold_implies_measure_axiom_main_implication_framework_2 : Prop := manifold_axiom_holds_main_implication_framework → measure_axiom_holds

def prop_c_cone_bound_implication_chain : Prop := full_closure_properties_bundle → manifold_axiom_holds_main_implication_framework → differential_operator_axiom_holds

def extended_structure_implies_integral_nonpositivity : Prop := extended_prop_structure_with_germ_mass_form → smooth_partition_of_unity_order_weight_and_properties_2 → open_set_integral_inequality → exponential_weighted_integral_nonpositive

def prop_implication_d_main_implication_framework : Prop := extended_prop_structure_with_germ_mass_form → witt_vector_valuation_span → bounded_weighted_integral_existence

def prop_implication_e_main_implication_framework : Prop := extended_prop_structure_with_germ_mass_form → refined_bump_function_existence → bounded_weighted_integral_existence → exponential_weighted_integral_nonpositive → pointwise_norm_inequality → cauchy_schwarz_integral_bound

def prop_implication_f_main_implication_framework : Prop := extended_prop_structure_with_germ_mass_form → bounded_linear_functional_representation → weighted_l2_existence_with_local_condition

def prop_h_cone_bound_implication_chain : Prop := extended_prop_structure_with_germ_mass_form → cauchy_riemann_approximation → integrality_condition_valuation_transcendence

def prop_implication_h_main_implication_framework : Prop := extended_prop_structure_with_germ_mass_form → divisor_tree_data → cauchy_schwarz_integral_bound → weighted_l2_existence_with_local_condition → integrality_condition_valuation_transcendence → twisted_product_type

def implicit_function_roots_2 : Prop := extended_prop_structure_with_germ_mass_form → good_weight_condition → local_section_weighted_sum_bound

def prop_implication_j_main_implication_framework : Prop := extended_prop_structure_with_germ_mass_form → good_weight_condition → main_sieve_estimate → log_smoothness_and_hessian → rat_lift_offset_structure

def prop_implication_k_main_implication_framework : Prop := extended_prop_structure_with_germ_mass_form → good_weight_condition → log_smoothness_and_hessian → rat_lift_offset_structure → twisted_product_type → weighted_integral_approximation_on_epsilon_ball

def prop_implication_l_main_implication_framework : Prop := extended_prop_structure_with_germ_mass_form → good_weight_condition → log_smoothness_and_hessian → local_section_weighted_sum_bound → weighted_integral_approximation_on_epsilon_ball → weighted_integral_approximation_on_compact_set

def prop_implication_m_main_implication_framework : Prop := extended_prop_structure_with_germ_mass_form → circuit_complexity_encoding → vitali_convergence

def order_prop_4_section_nonvanishing : Prop := extended_prop_structure_with_germ_mass_form → vitali_convergence → finite_places_bijection

def prop_implication_o_main_implication_framework : Prop := extended_prop_structure_with_germ_mass_form → polynomial_nonvanishing_decomposition → weighted_integral_approximation_on_compact_set → finite_places_bijection → polynomial_base_weighted_approximation

def prop_implication_p_main_implication_framework : Prop := manifold_axiom_holds_main_implication_framework → covering_basic_properties → covering_measure_properties → extended_scheme_height_properties

def extension_prop : Prop := good_weight_condition → slice_compatibility_with_chart

def multi_implication_prop : Prop := extended_prop_structure_with_germ_mass_form → good_weight_condition → log_smoothness_and_hessian → supremum_exp_log_identity → extended_scheme_height_properties → slice_compatibility_with_chart → polynomial_base_weighted_approximation →
    structure_embedding

def triple_implication_prop_main_implication_framework : Prop := good_weight_condition → covering_slice_properties → structure_embedding → bump_function_estimate

structure conjunction_bundle_main_implication_framework : Prop where
  ideal_all_coeffs : directional_derivative_properties
  ideal_strict_coeffs : first_implies_second
  base_implies_chain_2 : base_implies_chain_a_main_implication_framework_2
  base_implies_chain : base_implies_chain_b
  partition : smooth_partition_of_unity_order_weight_and_properties_2
  smoothed_step_function : base_implies_target_a
  base_implies_chain_c_2 : base_implies_chain_c
  base_implies_target_2 : base_implies_target_b
  base_implies_target : base_implies_target_c_2
  cut : base_implies_target_d
  lintegral_level_set_bound : base_implies_target_e
  step_matrix_sub : good_weight_condition
  density : supremum_exp_log_identity
  project : witt_vector_valuation_span
  bounded_linear_rep : bounded_linear_functional_representation
  diagonal : circuit_complexity_encoding
  def_witt_subring_supported_away_3 : inner_product_norm
  manifold_implies : base_implies_germ
  manifold_implies_measure : manifold_implies_measure_axiom_main_implication_framework_2
  cone_bound_implication_2 : prop_c_cone_bound_implication_chain
  extended_implies_nonpos : extended_structure_implies_integral_nonpositivity
  decompose : prop_implication_d_main_implication_framework
  prop_implication_e : prop_implication_e_main_implication_framework
  prop_f_implication : prop_implication_f_main_implication_framework
  regular : prop_h_cone_bound_implication_chain
  equivariant_adjoint_subring : prop_implication_h_main_implication_framework
  analytic_continuation_imaginary_axis : implicit_function_roots_2
  gaussian_weighted_cutoff : prop_implication_j_main_implication_framework
  prop_k_implication : prop_implication_k_main_implication_framework
  prop_implication_11 : prop_implication_l_main_implication_framework
  main_implication : prop_implication_m_main_implication_framework
  limit : order_prop_4_section_nonvanishing
  prop_implication_o : prop_implication_o_main_implication_framework
  conjunction_2 : prop_implication_p_main_implication_framework
  extension_prop_2 : extension_prop
  extension : multi_implication_prop
  bump_function_estimate_result : triple_implication_prop_main_implication_framework

theorem conjunction_bundle_main_implication_framework.top (s : conjunction_bundle_main_implication_framework) (second_derivative_axioms_2 : second_derivative_axioms) (cauchy_integral_torus_2 : cauchy_integral_torus)
    (h_triple_implication : bochner_inequality_with_compensation) (chain_a_main : cauchy_riemann_approximation) (covering_basic_props : covering_basic_properties) (covering_implies_bound : covering_measure_properties)
    (covering_slice : covering_slice_properties) : structure_embedding ∧ bump_function_estimate := by
  have ideal_all_coeffs : directional_derivative_properties := s.ideal_all_coeffs
  have ideal_strict_coeffs : second_order_derivative_properties := s.ideal_strict_coeffs ideal_all_coeffs
  have full_closure_structure_instance : full_closure_properties_bundle := ⟨second_derivative_axioms_2, cauchy_integral_torus_2, ideal_all_coeffs, ideal_strict_coeffs⟩
  have base_implies_chain_2 : global_integral_inequality := s.base_implies_chain_2 full_closure_structure_instance h_triple_implication
  have base_implies_chain : open_set_integral_inequality := s.base_implies_chain full_closure_structure_instance base_implies_chain_2
  have partition : smooth_partition_of_unity_order_weight_and_properties_2 := s.partition
  have smoothed_step_function : langlands_T_sequence_bounds := s.smoothed_step_function full_closure_structure_instance
  have base_implies_chain_c_2 : refined_bump_function_existence := s.base_implies_chain_c_2 full_closure_structure_instance smoothed_step_function
  have base_implies_target_2 : divisor_tree_data := s.base_implies_target_2 full_closure_structure_instance
  have base_implies_target : log_smoothness_and_hessian := s.base_implies_target full_closure_structure_instance
  have cut : main_sieve_estimate := s.cut full_closure_structure_instance
  have lintegral_level_set_bound : polynomial_nonvanishing_decomposition := s.lintegral_level_set_bound full_closure_structure_instance
  have step_matrix_sub : good_weight_condition := s.step_matrix_sub
  have density : supremum_exp_log_identity := s.density
  have project : witt_vector_valuation_span := s.project
  have bounded_linear_rep : bounded_linear_functional_representation := s.bounded_linear_rep
  have diagonal : circuit_complexity_encoding := s.diagonal
  have def_witt_subring_supported_away_3 : pointwise_norm_inequality := s.def_witt_subring_supported_away_3 full_closure_structure_instance
  have manifold_implies : manifold_axiom_holds_main_implication_framework := s.manifold_implies full_closure_structure_instance
  have manifold_implies_measure : measure_axiom_holds := s.manifold_implies_measure manifold_implies
  have cone_bound_implication_2 : differential_operator_axiom_holds := s.cone_bound_implication_2 full_closure_structure_instance manifold_implies
  have h_level_set_bound : extended_prop_structure_with_germ_mass_form := ⟨full_closure_structure_instance, manifold_implies, manifold_implies_measure, cone_bound_implication_2⟩
  have extended_implies_nonpos : exponential_weighted_integral_nonpositive := s.extended_implies_nonpos h_level_set_bound partition base_implies_chain
  have decompose : bounded_weighted_integral_existence := s.decompose h_level_set_bound project
  have prop_implication_e : cauchy_schwarz_integral_bound := s.prop_implication_e
    h_level_set_bound base_implies_chain_c_2 decompose extended_implies_nonpos def_witt_subring_supported_away_3
  have prop_f_implication : weighted_l2_existence_with_local_condition := s.prop_f_implication h_level_set_bound bounded_linear_rep
  have regular : integrality_condition_valuation_transcendence := s.regular h_level_set_bound chain_a_main
  have equivariant_adjoint_subring : twisted_product_type := s.equivariant_adjoint_subring
    h_level_set_bound base_implies_target_2 prop_implication_e prop_f_implication regular
  have analytic_continuation_imaginary_axis : local_section_weighted_sum_bound := s.analytic_continuation_imaginary_axis h_level_set_bound step_matrix_sub
  have gaussian_weighted_cutoff : rat_lift_offset_structure := s.gaussian_weighted_cutoff h_level_set_bound step_matrix_sub cut base_implies_target
  have prop_k_implication : weighted_integral_approximation_on_epsilon_ball := s.prop_k_implication
    h_level_set_bound step_matrix_sub base_implies_target gaussian_weighted_cutoff equivariant_adjoint_subring
  have prop_implication_11 : weighted_integral_approximation_on_compact_set := s.prop_implication_11
    h_level_set_bound step_matrix_sub base_implies_target analytic_continuation_imaginary_axis prop_k_implication
  have main_implication : vitali_convergence := s.main_implication h_level_set_bound diagonal
  have limit : finite_places_bijection := s.limit h_level_set_bound main_implication
  have prop_implication_o : polynomial_base_weighted_approximation := s.prop_implication_o h_level_set_bound lintegral_level_set_bound prop_implication_11 limit
  have conjunction_2 : extended_scheme_height_properties := s.conjunction_2 manifold_implies covering_basic_props covering_implies_bound
  have extension_prop_2 : slice_compatibility_with_chart := s.extension_prop_2 step_matrix_sub
  have extension : structure_embedding := s.extension
    h_level_set_bound step_matrix_sub base_implies_target density conjunction_2 extension_prop_2 prop_implication_o
  have bump_function_estimate_result : bump_function_estimate := s.bump_function_estimate_result step_matrix_sub covering_slice extension
  exact ⟨extension, bump_function_estimate_result⟩

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
