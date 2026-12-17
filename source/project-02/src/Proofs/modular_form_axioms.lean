import Proofs.ultrafilter_transcendence

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open derivation_interpolation_data

structure verification_structure_A : Prop extends main_structure where
  h_compatible_derivation : derivation_interpolation_data.every_presentation_admits_compatible_derivation
  derivations_proportional : derivation_interpolation_data.derivations_compatible_with_presentation_are_proportional
  snoc_ideal_kernel : derivation_interpolation_data.snoc_presentation_ideal_kernel
  derivation_permutation_compat : derivation_interpolation_data.derivation_compatible_up_to_permutation
  h_jacobian_pres : jacobian_presentation_property
  cramer_determinant : derivation_interpolation_data.cramer_rule_determinant
  frobenius_measure : derivation_interpolation_data.frobenius_energy_measure
  trivial_square_zero : derivation_interpolation_data.trivial_square_zero_spec
  smoothness_from_nonzero : derivation_interpolation_data.local_smoothness_from_nonzero_derivation
  homogeneous_height_bounds : derivation_interpolation_data.coordinate_ring_property
  delta_image_ideal_3 : derivation_interpolation_data.delta_image_ideal_properties
  h_derivation_3 : derivation_existence_conjecture
  uniform_bounded_fiber_degree_2 : derivation_interpolation_data.uniform_bounded_fiber_degree
  bounded_specialization_prop : derivation_interpolation_data.bounded_specialization_property
  smooth_rel_dim_one : derivation_interpolation_data.smooth_relative_dim_one_implies_domain
  charzero_transfer : derivation_interpolation_data.ultraproduct_charzero_transfer
  fin_two_finiteness : derivation_interpolation_data.fin_two_finsupp_finiteness
  ultraproduct_field_transfer : derivation_interpolation_data.ultraproduct_intermediate_field_transfer
  ultraproduct_transfer_3 : derivation_interpolation_data.ultraproduct_transcendence_transfer_scheme_function_field_main_construction_3
  adjoin_decomposition : derivation_interpolation_data.algebraic_element_adjoin_decomposition
  ultraproduct_adjoin_transfer : derivation_interpolation_data.ultraproduct_transcendental_adjoin_transfer
  transc_deg_bound : derivation_interpolation_data.transcendental_element_degree_bound
  integral_degree_bound_2 : derivation_interpolation_data.integral_degree_bound
  ultraproduct_adjoin_eq : derivation_interpolation_data.ultraproduct_transcendental_adjoin_equality
  hermitian_form_matrix : derivation_interpolation_data.hermitian_form_structure_matrix_quadratic_forms_3
  witt_vector_bounds_2 : derivation_interpolation_data.witt_vector_coeff_bounds
  valuation_divisor_identities : derivation_interpolation_data.countability_condition
  option_ext_prop : derivation_interpolation_data.nonarchimedean_log_bound
  valuation_bounds_6 : derivation_interpolation_data.root_log_height_bound
  log_height_bounds_4 : derivation_interpolation_data.log_height_bounds_2
  height_bound_4 : derivation_interpolation_data.height_bound_finite_type
  h_standard_filtrations : derivation_interpolation_data.standard_filtrations_exist
  valuation_subring_data : derivation_interpolation_data.ultrafilter_valuation_subring_scheme_function_field_main_construction
  filtration_comb_bound : derivation_interpolation_data.filtration_linear_combination_bound
  measurability_integral_bound_3 : derivation_interpolation_data.measurability_integral_bound
  closed_ball_integral_bound_2 : derivation_interpolation_data.closed_ball_integral_bound
  integral_bound_2 : derivation_interpolation_data.transcendence_measure_bound_scheme_function_field_main_construction
  transcendence_crit : derivation_interpolation_data.valuation_transcendence_criterion
  height_bounds_8 : derivation_interpolation_data.has_disjoint_union_axioms
  val_ring_axioms : derivation_interpolation_data.valuation_ring_axioms_integral_scheme
  quasi_theta_properties_2 : derivation_interpolation_data.affine_open_valuation_axioms
  stalk_specialization : derivation_interpolation_data.evaluation_at_maximal_ideal
  point_eval_uniqueness : point_evaluation_uniqueness
  ultrafilter_limit_valuation_axioms_2 : derivation_interpolation_data.ultrafilter_limit_valuation_axioms
  bivariate_eval_subalgebra_2 : derivation_interpolation_data.bivariate_eval_subalgebra
  finite_cover_bound : derivation_interpolation_data.finite_cover_specialization_bound
  witt_vector_eval_bounds : derivation_interpolation_data.function_field_decomposition
  specialization_property_2 : derivation_interpolation_data.double_cover_specialization_property
  iterative_approx_estimates : derivation_interpolation_data.iterative_approximation_estimates
  curve_over_field_axiom_2 : derivation_interpolation_data.curve_over_field_axiom
  affine_open_finite_gen : derivation_interpolation_data.affine_open_subalgebra_finite_gen
  transcendental_deriv_rel : derivation_interpolation_data.transcendental_derivative_relation
  w_smooth_integral : derivation_interpolation_data.smooth_relative_dim1_implies_geometrically_integral
  poly_degree_scaling : derivation_interpolation_data.multivariate_polynomial_degree_scaling
  transcendental_valuation_ratio_unit : derivation_interpolation_data.scale_params
  log_height_infinite_place_bound_2 : derivation_interpolation_data.log_height_infinite_place_bound
  h_ideal_membership_4 : derivation_interpolation_data.positive_power_ideal_membership
  nonvanishing_deriv_trivialization : derivation_interpolation_data.nonvanishing_derivative_local_trivialization
  sieve_main_bounds_3 : derivation_interpolation_data.regularity_condition
  ratio_subalgebra_smooth : derivation_interpolation_data.open_set_characterization
  extended_poly_valuation_cond : derivation_interpolation_data.extended_polynomial_valuation_conditions
  mv_poly_iterated : derivation_interpolation_data.local_ring_hom_extension_property
  smooth_point_condition_2 : derivation_interpolation_data.smooth_point_condition
  stalk_derivations : derivation_interpolation_data.discriminant_exists
  wit_polynomial_condition_2 : derivation_interpolation_data.wit_polynomial_condition
  specialization_property_3 : derivation_interpolation_data.number_field_specialization_property
  rel_dim_one_smooth : derivation_interpolation_data.relative_dimension_one_smooth
  tangent_lift_exists_2 : derivation_interpolation_data.tangent_lift_exists
  main_construction_2 : derivation_interpolation_data.transcendental_extension_isomorphism_scheme_function_field_main_construction
  specialization_property : derivation_interpolation_data.basic_open_specialization_property
  mv_poly_approximation : derivation_interpolation_data.local_covering_regulation
  local_regulation : derivation_interpolation_data.local_algebraic_regulation
  global_regulation : derivation_interpolation_data.global_algebraic_regulation
  h_transcendental_finite : derivation_interpolation_data.bounded_finiteness_condition
  uniform_regulation_bound_2 : derivation_interpolation_data.uniform_regulation_bound
  pullback_height_bound : pullback_height_bound_conjecture
  h_height_bound_field_ext : height_bound_implication_field_extension_valuation

theorem pole_instance (s : derivation_interpolation_data.valuation_subring_axioms) (b : main_structure) : verification_structure_A :=
  have s_bound := s.scheme_field_implication b
  have s_apply_4 := s.scheme_field_construction_3 b
  have s_applied_7 := s.scheme_function_field_main b
  have h_witness_130 := s.scheme_field_impl_chain b
  have s_result_2 := s.scheme_field_construction_2 b s_bound s_apply_4 s_applied_7 h_witness_130
  have s_bound_result := s.lift_preserves_bound_2 b
  have rank' := s.birational_main_implies b
  have shift_le_x := s.main_implication_17 b
  have s_b := s.birational_implies_main b
  have h_s_w_apply := s.scheme_construction b s_bound
  have h_s_apply_17 := s.scheme_construction_implies b
  have s_applied_10 := s.implies_construction b s_bound
  have h_apply_5 := s.main_construction_14 b
  have h_s_applied_4 := s.scheme_field_impl b s_bound_result h_apply_5
  have s_applied_8 := s.prop_implies_field_construction b
  have h_apply_21 := s.prop_implies_construction b
  have s_applied_15 := s.scheme_field b
  have s_apply_b := s.prop_implies_main_construction b
  have h_s_witness_2 := s.scheme_function_field_construction b
  have h_23 := s.scheme_func_field b
  have h_apply_s := s.main_implication_2_3 b s_apply_b h_s_witness_2 h_23
  have s_witness := s.scheme_field_construction b
  have relation' := s.chart_ring_implies_interp b
  have relation_instance := s.scheme_func_field_2 b s_applied_15 h_s_witness_2 h_apply_s s_witness relation'
  have s_apply_2 := s.main_construction_10 b
  have embed' := s.prop_impl_chain_2 b
  have embedding_result := s.cond_a_implies_bde b s_witness s_apply_2 embed'
  have clear_s_result := s.clearS b
  have s_5 := s.main_implication_2_2 b
  have s_applied_b_2 := s.log_height_coeff b s_5
  have h_aux_result := s.ultraproduct_valuation_prop b h_apply_21 s_applied_15 relation_instance embedding_result clear_s_result s_applied_b_2
  have h_apply_20 := s.hypothesis_implies_conclusion b
  have h_apply_15 := s.implies_conclusion_b_3 b
  have h_s_applied_2 := s.base_implies_conclusion_2 b
  have h_s_2 := s.birational_impl_main b
  have h_apply_32 := s.base_hyp_impl_conclusion b
  have apply_s := s.h_main_impl b h_s_2 h_apply_32
  have h_image_2 := s.base_implies_conclusion b
  have compare' := s.dual_space_heights b
  have h_s_applied := s.valuation_ring_impl b
  have h_s_property_2 := s.analytic_growth_bounds_4 b
  have s_applied_b := s.lift_preserves_height_bound b h_s_applied
  have h_applied_13 := s.valuation_ring_implication b h_s_applied s_applied_b
  have h_apply_6 := s.valuation_ring_impl_2 b h_s_applied s_applied_b h_s_property_2
  have h_applied_18 := s.valuation_ring_imp b h_s_applied s_applied_b h_s_property_2
  have h_s_applied_5 := s.valuation_ring_implication_4 b h_s_applied h_apply_21 h_apply_15 h_apply_6 h_applied_18
  have product' := s.alias_prop_d b h_s_applied
  have h_product := s.h_double_cover b h_s_applied s_applied_b h_s_property_2 h_s_applied_2 h_s_applied_5 product'
  have restrict' := s.nonarch_ext_prop b h_s_applied s_applied_b
  have s_applied_3 := s.curve_over_field b h_s_applied s_applied_b
  have s_property := s.h_affine_open_gen b
  have h_apply_30 := s.implies_transcendental_deriv b
  have s_applied_4 := s.smooth_relative_dim_one b s_applied_8
  have h_s_apply_3 := s.poly_degree_scaling_2 b
  have eventually_dominated_scale_arg := s.implies_bounded_lifting_2 b s_applied_3
  have dominated_scale := s.eight_hyp_to_height_bound b h_apply_20 apply_s h_image_2 compare' h_apply_30 eventually_dominated_scale_arg
  have h_sieve_bound_4 := s.pos_power_mem b
  have h_apply_result_2 := s.nonvanishing_deriv_chain b h_s_w_apply h_s_applied
  have s_apply_result_2 := s.h_specialized_bound b h_s_applied
  have s_apply_result := s.birational_implies_open b h_s_applied s_apply_result_2
  have atlas' := s.birational_implies_basis b h_s_apply_17 s_apply_result
  have h_restrict := s.local_ring_hom_ext b h_s_applied s_applied_b h_s_property_2 restrict' s_applied_3
  have h_restrict_result_2 := s.affine_open_finite b rank' shift_le_x h_s_applied s_applied_b restrict' s_property s_apply_result
    h_restrict
  have h_restricted := s.h_implication_chain_5 b s_bound_result h_s_applied s_applied_b restrict' s_apply_result_2 s_apply_result h_restrict
    h_restrict_result_2
  have h_restrict_result := s.prop_a8_implication b h_s_applied s_applied_b restrict' s_applied_3 s_apply_result_2 h_restrict h_restrict_result_2
  have restrict_result := s.h_chain_nine_hypotheses b h_s_applied s_applied_b restrict' s_applied_3 h_apply_30 s_apply_result_2
    h_restricted h_restrict_result
  have h_s_apply_6 := s.smoothness_hypothesis b s_b s_apply_result
  have h_apply_8 := s.chain_five_integrality b s_applied_4 s_apply_result h_s_apply_6
  have h_restrict_apply := s.term_ogjhqo b h_s_property_2 restrict' s_property h_restrict
  have h_bound_74 := s.chain_five_hypotheses b h_s_property_2 h_apply_8 h_restrict_apply
  have s_applied_13 := s.h_local_covering b h_s_applied
  have h_secondary_bound := s.chain_hypotheses b h_s_applied
  have apply_s_witness := s.chain_four_hyp b h_s_applied s_applied_b
  have h_applied_12 := s.chain_hypotheses_2 b h_s_applied_4 h_aux_result h_s_applied_2 s_applied_b h_s_property_2 s_apply_result_2 h_restrict
    h_restrict_result_2 h_bound_74
  have h_restrict_atlas := s.chain_fourteen_hyp b h_s_applied s_applied_b h_product restrict' s_applied_3 s_apply_result_2 atlas'
    restrict_result s_applied_13 h_secondary_bound apply_s_witness h_applied_12
  have h_s_result := s.chain_six_hypotheses b h_sieve_bound_4 h_apply_result_2 s_apply_result_2 s_applied_13
  have h_apply_result_5 := s.h_five_hypotheses b h_s_apply_3 dominated_scale h_restrict_atlas
  ⟨b, s_bound, s_apply_4, s_applied_7, h_witness_130, s_result_2, s_bound_result, rank', shift_le_x, s_b,
    h_s_w_apply, h_s_apply_17, s_applied_10, h_apply_5, h_s_applied_4, s_applied_8, h_apply_21, s_applied_15,
    s_apply_b, h_s_witness_2, h_23, h_apply_s, s_witness, relation', relation_instance, s_apply_2,
    embed', embedding_result, clear_s_result, s_5, s_applied_b_2, h_aux_result, h_apply_20, h_apply_15, h_s_applied_2, h_s_2,
    h_apply_32, apply_s, h_image_2, compare', h_s_applied, h_s_property_2, s_applied_b, h_applied_13, h_apply_6,
    h_applied_18, h_s_applied_5, product', h_product, restrict', s_applied_3, s_property, h_apply_30,
    s_applied_4, h_s_apply_3, eventually_dominated_scale_arg, dominated_scale, h_sieve_bound_4, h_apply_result_2, s_apply_result_2, s_apply_result,
    atlas', h_restrict, h_restrict_result_2, h_restricted, h_restrict_result, restrict_result, h_s_apply_6, h_apply_8, h_restrict_apply,
    h_bound_74, s_applied_13, h_secondary_bound, apply_s_witness, h_applied_12, h_restrict_atlas, h_s_result, h_apply_result_5⟩

def implies_existence_of_limit : Prop := verification_structure_A → existence_of_limit
def implies_uniqueness_of_limit : Prop := verification_structure_A → uniqueness_of_limit
def implies_compatibility_of_limits : Prop := verification_structure_A → compatibility_of_limits
def prop_full_chain_to_conclusion : Prop := verification_structure_A → epi_spec_lifting_property
def implies_specialization_factorization : Prop := verification_structure_A → specialization_factorization
def axioms_imply_ultrafilter_limit_transfer : Prop := verification_structure_A → existence_of_limit → uniqueness_of_limit → compatibility_of_limits → epi_spec_lifting_property → specialization_factorization → ultrafilter_limit_transfer
def axioms_factorization_imply_base_change_invariance : Prop := verification_structure_A → epi_spec_lifting_property → base_change_invariance
def axioms_imply_point_classification : Prop := verification_structure_A → point_classification
def axioms_imply_chart_completeness : Prop := verification_structure_A → chart_completeness
def full_axioms_to_frame_compat_prop : Prop := verification_structure_A → permutation_agreement_data
def prop_implication_b_modular_axioms_implications : Prop := verification_structure_A → point_classification → chart_completeness → permutation_agreement_data → finite_specialization_set
def axioms_imply_automorphism_infinite_orbit : Prop := verification_structure_A → automorphism_infinite_orbit
def prop_implication_d_modular_axioms_implications : Prop := verification_structure_A → automorphism_infinite_orbit → automorphism_extension_to_algebra
def prop_implication_e_modular_axioms_implications : Prop := verification_structure_A → base_change_invariance → finite_specialization_set → automorphism_extension_to_algebra → algebraically_closed_algebraicity
def prop_implication_f_modular_axioms_implications : Prop := verification_structure_A → base_change_invariance → algebraically_closed_algebraicity → unconditional_algebraicity
def prop_implication_g_modular_axioms_implications : Prop := verification_structure_A → ultrafilter_limit_transfer → unconditional_algebraicity → height_bound_on_chart_opens
def prop_implication_h_modular_axioms_implications : Prop := verification_structure_A → height_bound_on_chart_opens → all_heights_bounded_above
def prop_implication_i_statement : Prop := verification_structure_A → base_change_invariance → chart_completeness → all_heights_bounded_above → main_uniform_bound_conjecture
def axioms_imply_formally_unramified_nonvanishing : Prop := verification_structure_A → formally_unramified_nonvanishing
def axioms_imply_function_range_characterization : Prop := verification_structure_A → function_range_characterization
def prop_implication_l_modular_axioms_implications : Prop := verification_structure_A → formally_unramified_nonvanishing → function_range_characterization → division_vanishing_transfer
def prop_implication_m_modular_axioms_implications : Prop := verification_structure_A → function_range_characterization → division_vanishing_transfer → submodule_filtration_floor_decomposition
def axioms_imply_compact_power_regularity : Prop := verification_structure_A → compact_power_regularity
def prop_implication_o_modular_axioms_implications : Prop := verification_structure_A → compact_power_regularity → fiber_product_cover_bound
def axioms_imply_transcendental_height_bound : Prop := verification_structure_A → transcendental_height_bound
def axioms_imply_matrix_determinant_norm_bound : Prop := verification_structure_A → place_log_inequality
def triple_implication_modular_axioms_implications : Prop := verification_structure_A → transcendental_height_bound → place_log_inequality → height_ratio_bound_modular_axioms_implications
def axioms_imply_local_section_height_bound : Prop := verification_structure_A → local_section_height_bound
def axioms_imply_vanishing_section_height_bound : Prop := verification_structure_A → vanishing_section_height_bound
def five_hypothesis_implication_modular_axioms_implications : Prop := verification_structure_A → function_range_characterization → submodule_filtration_floor_decomposition → local_section_height_bound → vanishing_section_height_bound → existence_of_affine_cover_with_approximation
def five_hypothesis_implication_2_modular_axioms_implications_2 : Prop := verification_structure_A → main_uniform_bound_conjecture → function_range_characterization → fiber_product_cover_bound → existence_of_affine_cover_with_approximation → bounded_approximation_existence_modular_axioms_implications
def triple_implication_2 : Prop := verification_structure_A → height_ratio_bound_modular_axioms_implications → bounded_approximation_existence_modular_axioms_implications → main_reduction_theorem_field_extension_valuation

structure valuation_subring_axioms : Prop where
  implies_limit_exists : implies_existence_of_limit
  implies_uniqueness : implies_uniqueness_of_limit
  implies_limits_compat : implies_compatibility_of_limits
  full_chain_conclusion : prop_full_chain_to_conclusion
  implies_specialization : implies_specialization_factorization
  axioms_imply_transfer : axioms_imply_ultrafilter_limit_transfer
  base_change_invariance_2 : axioms_factorization_imply_base_change_invariance
  axioms_imply_classification : axioms_imply_point_classification
  axioms_imply_chart_completeness_2 : axioms_imply_chart_completeness
  lifted_discrete_value : full_axioms_to_frame_compat_prop
  birational_main_implication_2 : prop_implication_b_modular_axioms_implications
  axioms_imply_infinite_orbit : axioms_imply_automorphism_infinite_orbit
  prop_implication_16 : prop_implication_d_modular_axioms_implications
  prop_implication_e_modular : prop_implication_e_modular_axioms_implications
  modular_axioms_implication : prop_implication_f_modular_axioms_implications
  modular_axioms_implication_2 : prop_implication_g_modular_axioms_implications
  prop_implication_h_modular_axioms : prop_implication_h_modular_axioms_implications
  prop_implication_i : prop_implication_i_statement
  axioms_imply_unramified : axioms_imply_formally_unramified_nonvanishing
  function_range_axioms : axioms_imply_function_range_characterization
  axiom_implication : prop_implication_l_modular_axioms_implications
  modular_axioms_implications : prop_implication_m_modular_axioms_implications
  axioms_imply_regularity : axioms_imply_compact_power_regularity
  birational_implication : prop_implication_o_modular_axioms_implications
  transcendental_bound : axioms_imply_transcendental_height_bound
  det_norm_bound : axioms_imply_matrix_determinant_norm_bound
  triple_implication : triple_implication_modular_axioms_implications
  axioms_imply_local_section_height_bound_2 : axioms_imply_local_section_height_bound
  vanishing_height_bound : axioms_imply_vanishing_section_height_bound
  five_hyp_implication : five_hypothesis_implication_modular_axioms_implications
  modular_axioms_implication_3 : five_hypothesis_implication_2_modular_axioms_implications_2
  triple_impl_2 : triple_implication_2

theorem valuation_subring_axioms.top (s : valuation_subring_axioms) (b : verification_structure_A) : main_reduction_theorem_field_extension_valuation :=
  have s_applied_16 := s.implies_limit_exists b
  have h_apply_3 := s.implies_uniqueness b
  have h_apply_34 := s.implies_limits_compat b
  have derivation_isomorphism_scalar_multiple := s.full_chain_conclusion b
  have h_image_3 := s.implies_specialization b
  have derivation_iso_result := s.axioms_imply_transfer b s_applied_16 h_apply_3 h_apply_34 derivation_isomorphism_scalar_multiple h_image_3
  have scalar_multiple := s.base_change_invariance_2 b derivation_isomorphism_scalar_multiple
  have s_2 := s.axioms_imply_classification b
  have h_b_2 := s.axioms_imply_chart_completeness_2 b
  have h_bound_63 := s.lifted_discrete_value b
  have s_applied_11 := s.birational_main_implication_2 b s_2 h_b_2 h_bound_63
  have h_apply_12 := s.axioms_imply_infinite_orbit b
  have s_w_b := s.prop_implication_16 b h_apply_12
  have term_fqwbqs := s.prop_implication_e_modular b scalar_multiple s_applied_11 s_w_b
  have h_scalar_property := s.modular_axioms_implication b scalar_multiple term_fqwbqs
  have s_apply := s.modular_axioms_implication_2 b derivation_iso_result h_scalar_property
  have h_24 := s.prop_implication_h_modular_axioms b s_apply
  have h_s := s.prop_implication_i b scalar_multiple h_b_2 h_24
  have h_s_apply_12 := s.axioms_imply_unramified b
  have s_apply_3 := s.function_range_axioms b
  have h_apply_17 := s.axiom_implication b h_s_apply_12 s_apply_3
  have refine' := s.modular_axioms_implications b s_apply_3 h_apply_17
  have s_b_2 := s.axioms_imply_regularity b
  have h_s_bound_5 := s.birational_implication b s_b_2
  have h_s_bound_4 := s.transcendental_bound b
  have h_s_bound := s.det_norm_bound b
  have h_applied_2 := s.triple_implication b h_s_bound_4 h_s_bound
  have h_s_apply_b_2 := s.axioms_imply_local_section_height_bound_2 b
  have s_applied_5 := s.vanishing_height_bound b
  have h_result_38 := s.five_hyp_implication b s_apply_3 refine' h_s_apply_b_2 s_applied_5
  have h_result_19 := s.modular_axioms_implication_3 b h_s s_apply_3 h_s_bound_5 h_result_38
  have h_apply_result_6 := s.triple_impl_2 b h_applied_2 h_result_19
  h_apply_result_6

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
