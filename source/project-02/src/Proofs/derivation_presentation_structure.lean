import Proofs.discriminant_conductor_bound
import Proofs.spec_valuation_integral_scheme

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data

structure main_structure : Prop extends cone_hypotheses, small_prop_bundle where
  analytic_solution_set : root_continuation_monodromy
  lindelof_match : lindelof_matches_concrete_definition
  powers : power_lift_condition
  chain : chain_of_boxes
  subring_membership_2 : valuation_subring_membership_via_derivation
  order_coeff_char : order_and_coefficient_characterization
  field_morphism_lift : intermediate_field_morphism_lifting
  log_height_prop : height_bound_conjectures_2.adelic_structure.log_height_multiplicativity_conjecture_discriminant_height_main_2

theorem main_construction (s : large_prop_bundle) (b : cone_hypotheses) (h : height_bound_conjectures_2.adelic_structure.log_height_multiplicativity_conjecture_discriminant_height_main_2) : main_structure :=
  ⟨b, s.top b, s.alg_indep_implies_param b (s.order_weight_prop_2 b), s.alg_ind_implies_lindel b, s.graded_module_exists b, s.prop_chain_to_m_2 b, s.prop_a_f_j_2 b (s.graded_module_exists b),
    s.field_prop_a_implies b, s.alg_indep_lift b, h⟩

def implies_scheme_function_field_main_construction_2 : Prop := main_structure → every_presentation_admits_compatible_derivation
def implies_scheme_function_field_main_construction_3 : Prop := main_structure → derivations_compatible_with_presentation_are_proportional
def implies_scheme_function_field_main_construction_4 : Prop := main_structure → snoc_presentation_ideal_kernel
def implies_scheme_function_field_main_construction_5 : Prop := main_structure → derivation_compatible_up_to_permutation
def implies_scheme_function_field_main_construction_6 : Prop := main_structure → every_presentation_admits_compatible_derivation → derivations_compatible_with_presentation_are_proportional → snoc_presentation_ideal_kernel → derivation_compatible_up_to_permutation → jacobian_presentation_property
def lift_preserves_prop_f_bounded_complexity_framework_2 : Prop := main_structure → cramer_rule_determinant
def implies_scheme_function_field_main_construction_8 : Prop := main_structure → frobenius_energy_measure
def prop_a2_main_conjecture_and_valuation_frame : Prop := main_structure → trivial_square_zero_spec
def implies_scheme_function_field_main_construction_10 : Prop := main_structure → local_smoothness_from_nonzero_derivation
def implies_scheme_function_field_main_construction_11 : Prop := main_structure → every_presentation_admits_compatible_derivation → coordinate_ring_property
def implies_scheme_function_field_main_construction_12 : Prop := main_structure → delta_image_ideal_properties
def implies_scheme_function_field_main_construction_13 : Prop := main_structure → every_presentation_admits_compatible_derivation → derivation_existence_conjecture
def implies_scheme_function_field_main_construction_14 : Prop := main_structure → uniform_bounded_fiber_degree
def implies_scheme_function_field_main_construction_15 : Prop := main_structure → cramer_rule_determinant → uniform_bounded_fiber_degree → bounded_specialization_property
def prop_implies_scheme_function_field_main_construction_2 : Prop := main_structure → smooth_relative_dim_one_implies_domain
def prop_implies_scheme_function_field_main_construction_3 : Prop := main_structure → ultraproduct_charzero_transfer
def prop_implies_scheme_function_field_main_construction_4 : Prop := main_structure → fin_two_finsupp_finiteness
def prop_implies_scheme_function_field_main_construction_5 : Prop := main_structure → ultraproduct_intermediate_field_transfer
def prop_implies_scheme_function_field_main_construction_6 : Prop := main_structure → ultraproduct_transcendence_transfer_scheme_function_field_main_construction_3
def prop_implies_scheme_function_field_main_construction_7 : Prop := main_structure → algebraic_element_adjoin_decomposition
def prop_multi_implies_scheme_function_field_main_construction_2 : Prop := main_structure → ultraproduct_intermediate_field_transfer → ultraproduct_transcendence_transfer_scheme_function_field_main_construction_3 → algebraic_element_adjoin_decomposition → ultraproduct_transcendental_adjoin_transfer
def prop_implies_scheme_function_field_main_construction_8 : Prop := main_structure → transcendental_element_degree_bound
def theorem_yielding_interpolation_condition : Prop := main_structure → integral_degree_bound
def prop_multi_implies_scheme_function_field_main_construction_3 : Prop := main_structure → fin_two_finsupp_finiteness → ultraproduct_transcendence_transfer_scheme_function_field_main_construction_3 → ultraproduct_transcendental_adjoin_transfer → transcendental_element_degree_bound → integral_degree_bound →
  ultraproduct_transcendental_adjoin_equality
def prop_implies_scheme_function_field_main_construction_10 : Prop := main_structure → hermitian_form_structure_matrix_quadratic_forms_3
def prop_implies_scheme_function_field_main_construction_11 : Prop := main_structure → witt_vector_coeff_bounds
def cond_a_implies_b_d_e : Prop := main_structure → transcendental_element_degree_bound → hermitian_form_structure_matrix_quadratic_forms_3 → witt_vector_coeff_bounds → countability_condition
def cone_lift_transfer_2 : Prop := main_structure → nonarchimedean_log_bound
def prop_implies_scheme_function_field_main_construction_13 : Prop := main_structure → root_log_height_bound
def log_height_coefficient : Prop := main_structure → root_log_height_bound → log_height_bounds_2
def ultraproduct_valuation_chain_proposition : Prop := main_structure → ultraproduct_charzero_transfer → fin_two_finsupp_finiteness → ultraproduct_transcendental_adjoin_equality → countability_condition → nonarchimedean_log_bound → log_height_bounds_2 →
  height_bound_finite_type
def base_hypothesis_implies_conclusion_a : Prop := main_structure → standard_filtrations_exist
def base_hypothesis_implies_conclusion_b : Prop := main_structure → ultrafilter_valuation_subring_scheme_function_field_main_construction
def base_hypothesis_implies_conclusion_c : Prop := main_structure → filtration_linear_combination_bound
def base_hypothesis_implies_conclusion_d : Prop := main_structure → measurability_integral_bound
def base_hypothesis_implies_conclusion_e : Prop := main_structure → closed_ball_integral_bound
def triple_hypothesis_implies_conclusion_scheme_function_field_main_construction : Prop := main_structure → measurability_integral_bound → closed_ball_integral_bound → transcendence_measure_bound_scheme_function_field_main_construction
def base_hypothesis_implies_conclusion_f : Prop := main_structure → valuation_transcendence_criterion
def statement_triple_implies_k : Prop := main_structure → has_disjoint_union_axioms
def valuation_ring_implication_j : Prop := main_structure → valuation_ring_axioms_integral_scheme
def valuation_ring_implication_k : Prop := main_structure → affine_open_valuation_axioms
def cone_lift_preserves_embedding : Prop := main_structure → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal
def valuation_ring_implication_m : Prop := main_structure → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal → point_evaluation_uniqueness
def valuation_ring_implication_n : Prop := main_structure → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal → affine_open_valuation_axioms → ultrafilter_limit_valuation_axioms
def valuation_ring_implication_o : Prop := main_structure → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal → affine_open_valuation_axioms → bivariate_eval_subalgebra
def valuation_ring_implication_p : Prop := main_structure → valuation_ring_axioms_integral_scheme → ultraproduct_charzero_transfer → ultrafilter_valuation_subring_scheme_function_field_main_construction → ultrafilter_limit_valuation_axioms → bivariate_eval_subalgebra → finite_cover_specialization_bound
def alias_of_prop_d : Prop := main_structure → valuation_ring_axioms_integral_scheme → function_field_decomposition
def six_hypotheses_to_ultraproduct_and_double_cover : Prop := main_structure → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal → affine_open_valuation_axioms → filtration_linear_combination_bound → finite_cover_specialization_bound → function_field_decomposition → double_cover_specialization_property
def nonarchimedean_place_extension_prop : Prop := main_structure → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal → iterative_approximation_estimates
def three_hypotheses_to_curve_over_field : Prop := main_structure → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal → curve_over_field_axiom
def main_structure_implies_affine_open_finite_generation : Prop := main_structure → affine_open_subalgebra_finite_gen
def main_structure_implies_transcendental_derivative : Prop := main_structure → transcendental_derivative_relation
def two_hypotheses_to_smooth_relative_dim_one : Prop := main_structure → smooth_relative_dim_one_implies_domain → smooth_relative_dim1_implies_geometrically_integral
def main_structure_implies_polynomial_degree_scaling : Prop := main_structure → multivariate_polynomial_degree_scaling
def implies_bounded_lifting : Prop := main_structure → curve_over_field_axiom → scale_params
def eight_hypotheses_to_height_difference_bound : Prop := main_structure → standard_filtrations_exist → transcendence_measure_bound_scheme_function_field_main_construction → valuation_transcendence_criterion → has_disjoint_union_axioms → transcendental_derivative_relation → scale_params → log_height_infinite_place_bound
def main_structure_to_positive_power_ideal_membership : Prop := main_structure → positive_power_ideal_membership
def three_hypotheses_to_nonvanishing_derivative_trivialization : Prop := main_structure → coordinate_ring_property → valuation_ring_axioms_integral_scheme → nonvanishing_derivative_local_trivialization
def three_hypotheses_to_specialized_bound : Prop := main_structure → valuation_ring_axioms_integral_scheme → regularity_condition
def four_hypotheses_to_open_set_characterization : Prop := main_structure → valuation_ring_axioms_integral_scheme → regularity_condition → open_set_characterization
def three_hypotheses_to_transcendence_basis_data : Prop := main_structure → delta_image_ideal_properties → open_set_characterization → extended_polynomial_valuation_conditions
def six_hypotheses_to_local_ring_hom_extension : Prop := main_structure → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal → affine_open_valuation_axioms → iterative_approximation_estimates → curve_over_field_axiom → local_ring_hom_extension_property
def ten_hypotheses_to_affine_open_finite_gen : Prop := main_structure → frobenius_energy_measure → trivial_square_zero_spec → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal → iterative_approximation_estimates → affine_open_subalgebra_finite_gen → open_set_characterization →
  local_ring_hom_extension_property → smooth_point_condition
def implication_chain_ten_hypotheses : Prop := main_structure → cramer_rule_determinant → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal → iterative_approximation_estimates → regularity_condition → open_set_characterization → local_ring_hom_extension_property →
  smooth_point_condition → discriminant_exists
def prop_a8_implication_chain : Prop := main_structure → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal → iterative_approximation_estimates → curve_over_field_axiom → regularity_condition → local_ring_hom_extension_property → smooth_point_condition
  → wit_polynomial_condition
def implication_chain_nine_hypotheses : Prop := main_structure → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal → iterative_approximation_estimates → curve_over_field_axiom → transcendental_derivative_relation → regularity_condition →
  discriminant_exists → wit_polynomial_condition → number_field_specialization_property
def implication_chain_four_hypotheses_smoothness : Prop := main_structure → local_smoothness_from_nonzero_derivation → open_set_characterization → relative_dimension_one_smooth
def implication_chain_five_hypotheses_geometric_integrality : Prop := main_structure → smooth_relative_dim1_implies_geometrically_integral → open_set_characterization → relative_dimension_one_smooth → tangent_lift_exists
def implication_chain_six_hypotheses_transcendental : Prop := main_structure → affine_open_valuation_axioms → iterative_approximation_estimates → affine_open_subalgebra_finite_gen → local_ring_hom_extension_property → transcendental_extension_isomorphism_scheme_function_field_main_construction
def implication_chain_five_hypotheses_specialization : Prop := main_structure → affine_open_valuation_axioms → tangent_lift_exists → transcendental_extension_isomorphism_scheme_function_field_main_construction → basic_open_specialization_property
def implication_chain_three_hypotheses_local_covering : Prop := main_structure → valuation_ring_axioms_integral_scheme → local_covering_regulation
def implication_chain_three_hypotheses : Prop := main_structure → valuation_ring_axioms_integral_scheme → local_algebraic_regulation
def implication_chain_four_hypotheses : Prop := main_structure → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal → global_algebraic_regulation
def implication_chain_eleven_hypotheses : Prop := main_structure → bounded_specialization_property → height_bound_finite_type → filtration_linear_combination_bound → evaluation_at_maximal_ideal → affine_open_valuation_axioms → regularity_condition →
  local_ring_hom_extension_property → smooth_point_condition → basic_open_specialization_property → bounded_finiteness_condition
def implication_chain_fourteen_hypotheses : Prop := main_structure → valuation_ring_axioms_integral_scheme → evaluation_at_maximal_ideal → double_cover_specialization_property → iterative_approximation_estimates → curve_over_field_axiom → regularity_condition → extended_polynomial_valuation_conditions →
  number_field_specialization_property → local_covering_regulation → local_algebraic_regulation → global_algebraic_regulation → bounded_finiteness_condition → uniform_regulation_bound
def implication_chain_six_hypotheses : Prop := main_structure → positive_power_ideal_membership → nonvanishing_derivative_local_trivialization → regularity_condition → local_covering_regulation → pullback_height_bound_conjecture
def implication_chain_five_hypotheses : Prop := main_structure → multivariate_polynomial_degree_scaling → log_height_infinite_place_bound → uniform_regulation_bound → height_bound_implication_field_extension_valuation

structure valuation_subring_axioms : Prop where
  scheme_field_implication : implies_scheme_function_field_main_construction_2
  scheme_field_construction_3 : implies_scheme_function_field_main_construction_3
  scheme_function_field_main : implies_scheme_function_field_main_construction_4
  scheme_field_impl_chain : implies_scheme_function_field_main_construction_5
  scheme_field_construction_2 : implies_scheme_function_field_main_construction_6
  lift_preserves_bound_2 : lift_preserves_prop_f_bounded_complexity_framework_2
  birational_main_implies : implies_scheme_function_field_main_construction_8
  main_implication_17 : prop_a2_main_conjecture_and_valuation_frame
  birational_implies_main : implies_scheme_function_field_main_construction_10
  scheme_construction : implies_scheme_function_field_main_construction_11
  scheme_construction_implies : implies_scheme_function_field_main_construction_12
  implies_construction : implies_scheme_function_field_main_construction_13
  main_construction_14 : implies_scheme_function_field_main_construction_14
  scheme_field_impl : implies_scheme_function_field_main_construction_15
  prop_implies_field_construction : prop_implies_scheme_function_field_main_construction_2
  prop_implies_construction : prop_implies_scheme_function_field_main_construction_3
  scheme_field : prop_implies_scheme_function_field_main_construction_4
  prop_implies_main_construction : prop_implies_scheme_function_field_main_construction_5
  scheme_function_field_construction : prop_implies_scheme_function_field_main_construction_6
  scheme_func_field : prop_implies_scheme_function_field_main_construction_7
  main_implication_2_3 : prop_multi_implies_scheme_function_field_main_construction_2
  scheme_field_construction : prop_implies_scheme_function_field_main_construction_8
  chart_ring_implies_interp : theorem_yielding_interpolation_condition
  scheme_func_field_2 : prop_multi_implies_scheme_function_field_main_construction_3
  main_construction_10 : prop_implies_scheme_function_field_main_construction_10
  prop_impl_chain_2 : prop_implies_scheme_function_field_main_construction_11
  cond_a_implies_bde : cond_a_implies_b_d_e
  clearS : cone_lift_transfer_2
  main_implication_2_2 : prop_implies_scheme_function_field_main_construction_13
  log_height_coeff : log_height_coefficient
  ultraproduct_valuation_prop : ultraproduct_valuation_chain_proposition
  hypothesis_implies_conclusion : base_hypothesis_implies_conclusion_a
  implies_conclusion_b_3 : base_hypothesis_implies_conclusion_b
  base_implies_conclusion_2 : base_hypothesis_implies_conclusion_c
  birational_impl_main : base_hypothesis_implies_conclusion_d
  base_hyp_impl_conclusion : base_hypothesis_implies_conclusion_e
  h_main_impl : triple_hypothesis_implies_conclusion_scheme_function_field_main_construction
  base_implies_conclusion : base_hypothesis_implies_conclusion_f
  dual_space_heights : statement_triple_implies_k
  valuation_ring_impl : valuation_ring_implication_j
  analytic_growth_bounds_4 : valuation_ring_implication_k
  lift_preserves_height_bound : cone_lift_preserves_embedding
  valuation_ring_implication : valuation_ring_implication_m
  valuation_ring_impl_2 : valuation_ring_implication_n
  valuation_ring_imp : valuation_ring_implication_o
  valuation_ring_implication_4 : valuation_ring_implication_p
  alias_prop_d : alias_of_prop_d
  h_double_cover : six_hypotheses_to_ultraproduct_and_double_cover
  nonarch_ext_prop : nonarchimedean_place_extension_prop
  curve_over_field : three_hypotheses_to_curve_over_field
  h_affine_open_gen : main_structure_implies_affine_open_finite_generation
  implies_transcendental_deriv : main_structure_implies_transcendental_derivative
  smooth_relative_dim_one : two_hypotheses_to_smooth_relative_dim_one
  poly_degree_scaling_2 : main_structure_implies_polynomial_degree_scaling
  implies_bounded_lifting_2 : implies_bounded_lifting
  eight_hyp_to_height_bound : eight_hypotheses_to_height_difference_bound
  pos_power_mem : main_structure_to_positive_power_ideal_membership
  nonvanishing_deriv_chain : three_hypotheses_to_nonvanishing_derivative_trivialization
  h_specialized_bound : three_hypotheses_to_specialized_bound
  birational_implies_open : four_hypotheses_to_open_set_characterization
  birational_implies_basis : three_hypotheses_to_transcendence_basis_data
  local_ring_hom_ext : six_hypotheses_to_local_ring_hom_extension
  affine_open_finite : ten_hypotheses_to_affine_open_finite_gen
  h_implication_chain_5 : implication_chain_ten_hypotheses
  prop_a8_implication : prop_a8_implication_chain
  h_chain_nine_hypotheses : implication_chain_nine_hypotheses
  smoothness_hypothesis : implication_chain_four_hypotheses_smoothness
  chain_five_integrality : implication_chain_five_hypotheses_geometric_integrality
  term_ogjhqo : implication_chain_six_hypotheses_transcendental
  chain_five_hypotheses : implication_chain_five_hypotheses_specialization
  h_local_covering : implication_chain_three_hypotheses_local_covering
  chain_hypotheses : implication_chain_three_hypotheses
  chain_four_hyp : implication_chain_four_hypotheses
  chain_hypotheses_2 : implication_chain_eleven_hypotheses
  chain_fourteen_hyp : implication_chain_fourteen_hypotheses
  chain_six_hypotheses : implication_chain_six_hypotheses
  h_five_hypotheses : implication_chain_five_hypotheses

structure constructible_set_conclusion_bundle : Prop where
  height_bound_13 : height_bound_implication_field_extension_valuation
  evaluation_uniqueness_2 : point_evaluation_uniqueness
  jacobian_presentation : jacobian_presentation_property
  lemma_k_prop_b : derivation_existence_conjecture
  pullback_height_bnd : pullback_height_bound_conjecture

theorem valuation_subring_axioms.top (s : valuation_subring_axioms) (b : main_structure) : constructible_set_conclusion_bundle :=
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
  ⟨h_apply_result_5, h_applied_13, s_result_2, s_applied_10, h_s_result⟩

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
