import Proofs.lindelof_integral_embeddings

namespace bounded_height_framework.smooth_proper_integral_curve

structure cone_hypotheses : Prop extends extended_structure_field_extension_valuation, conclusion_bundle_structure where
  trans_deg_condition : transcendental_degree_condition
  chi_norm_sq_vanishes : vanishing_at_points

theorem conjunction_of_all_conditions.opaque_instance_construction (s : conjunction_of_all_conditions) (b : extended_structure_field_extension_valuation) : cone_hypotheses := ⟨b, s.top b, s.quotient_prop_def b, s.theorem_type_six b⟩

def implies_field_extension_valuation_4 : Prop := cone_hypotheses → tower_solution
def algebraic_independence_implies_parametrization : Prop := cone_hypotheses → tower_solution → root_continuation_monodromy
def algebraic_independence_implies_lindelof_scaling : Prop := cone_hypotheses → root_continuation_monodromy → lindelof_scaling_identity
def algebraic_independence_implies_lindelof_concrete : Prop := cone_hypotheses → lindelof_matches_concrete_definition
def prop_a_implies_f : Prop := cone_hypotheses → power_lift_condition
def prop_chain_to_m : Prop := cone_hypotheses → chain_of_boxes
def prop_a_implies_c_g_h : Prop := cone_hypotheses → lindelof_scaling_identity → chain_of_boxes → lindelof_complex_bound
def prop_a_f_g_i : Prop := cone_hypotheses → power_lift_condition → chain_of_boxes → lindelof_absolute_value_equivalence
def prop_a_f_j : Prop := cone_hypotheses → power_lift_condition → valuation_subring_membership_via_derivation
def prop_a_f_g_j_k : Prop := cone_hypotheses → power_lift_condition → chain_of_boxes → valuation_subring_membership_via_derivation → algebraic_dependence_pair
def prop_a_f_g_j_k_l : Prop := cone_hypotheses → power_lift_condition → chain_of_boxes → valuation_subring_membership_via_derivation → algebraic_dependence_pair → valuation_characterization_via_embeddings
def prop_a_implies_m : Prop := cone_hypotheses → order_and_coefficient_characterization
def algebraic_independence_implies_transcendental_adjoin_preservation_field_extension_valuation_3 : Prop := cone_hypotheses → transcendental_adjoin_preservation
def algebraic_independence_and_adjoin_implies_valuation_order_extension : Prop := cone_hypotheses → transcendental_adjoin_preservation → valuation_order_extension_property
def algebraic_independence_implies_intermediate_field_morphism_lifting : Prop := cone_hypotheses → intermediate_field_morphism_lifting
def algebraic_independence_implies_pair_cardinality_injectivity : Prop := cone_hypotheses → pair_cardinality_injectivity
def algebraic_independence_chain_to_transcendental_periodicity : Prop := cone_hypotheses → lindelof_scaling_identity → lindelof_matches_concrete_definition → power_lift_condition → order_and_coefficient_characterization → transcendental_periodicity_condition
def algebraic_independence_chain_to_base_change_compatibility : Prop := cone_hypotheses → valuation_order_extension_property → intermediate_field_morphism_lifting → pair_cardinality_injectivity → base_change_compatibility_condition
def algebraic_independence_chain_to_order_coefficient_characterization : Prop := cone_hypotheses → lindelof_matches_concrete_definition → chain_of_boxes → lindelof_complex_bound → lindelof_absolute_value_equivalence → valuation_characterization_via_embeddings →
  order_and_coefficient_characterization → height_equality_condition
def algebraic_independence_chain_to_counting_function_equivalence : Prop := cone_hypotheses → pair_cardinality_injectivity → base_change_compatibility_condition → height_equality_condition → counting_function_equivalence

structure large_prop_bundle : Prop where
  order_weight_prop_2 : implies_field_extension_valuation_4
  alg_indep_implies_param : algebraic_independence_implies_parametrization
  h_indep_implies_scaling : algebraic_independence_implies_lindelof_scaling
  alg_ind_implies_lindel : algebraic_independence_implies_lindelof_concrete
  graded_module_exists : prop_a_implies_f
  prop_chain_to_m_2 : prop_chain_to_m
  prop_a_implies_c_g_h_2 : prop_a_implies_c_g_h
  prop_a_f_g_i_2 : prop_a_f_g_i
  prop_a_f_j_2 : prop_a_f_j
  prop_a_f_g_j_k_2 : prop_a_f_g_j_k
  prop_bundle : prop_a_f_g_j_k_l
  field_prop_a_implies : prop_a_implies_m
  h_adjoin_valuation : algebraic_independence_implies_transcendental_adjoin_preservation_field_extension_valuation_3
  alg_indep_valuation_order : algebraic_independence_and_adjoin_implies_valuation_order_extension
  alg_indep_lift : algebraic_independence_implies_intermediate_field_morphism_lifting
  pair_cardinality_inj : algebraic_independence_implies_pair_cardinality_injectivity
  alg_indep_to_periodicity : algebraic_independence_chain_to_transcendental_periodicity
  base_change_compat_3 : algebraic_independence_chain_to_base_change_compatibility
  alg_indep_order_char : algebraic_independence_chain_to_order_coefficient_characterization
  alg_indep_chain : algebraic_independence_chain_to_counting_function_equivalence

structure small_prop_bundle : Prop where
  transcendental_periodicity_condition_holds : transcendental_periodicity_condition
  base_change_compatibility_condition_holds : base_change_compatibility_condition
  height_equality_condition_holds : height_equality_condition
  counting_equiv : counting_function_equivalence
  card_injectivity : pair_cardinality_injectivity

theorem large_prop_bundle.top (s : large_prop_bundle) (b : cone_hypotheses) : small_prop_bundle :=
  have branch' := s.order_weight_prop_2 b
  have branch_apply := s.alg_indep_implies_param b branch'
  have h_s_apply := s.h_indep_implies_scaling b branch_apply
  have h_field_property_2 := s.alg_ind_implies_lindel b
  have h_s_bound_3 := s.graded_module_exists b
  have fderiv_eval2_mv_polynomial := s.prop_chain_to_m_2 b
  have h_fderiv := s.prop_a_implies_c_g_h_2 b h_s_apply fderiv_eval2_mv_polynomial
  have fderiv_eval_2 := s.prop_a_f_g_i_2 b h_s_bound_3 fderiv_eval2_mv_polynomial
  have s_apply_10 := s.prop_a_f_j_2 b h_s_bound_3
  have fderiv_eval := s.prop_a_f_g_j_k_2 b h_s_bound_3 fderiv_eval2_mv_polynomial s_apply_10
  have h_fderiv_eval := s.prop_bundle b h_s_bound_3 fderiv_eval2_mv_polynomial s_apply_10 fderiv_eval
  have h_10 := s.field_prop_a_implies b
  have h_s_apply_8 := s.h_adjoin_valuation b
  have h_apply_19 := s.alg_indep_valuation_order b h_s_apply_8
  have valuation_bound_16 := s.alg_indep_lift b
  have apply_s_2 := s.pair_cardinality_inj b
  have h_s_apply_10 := s.alg_indep_to_periodicity b h_s_apply h_field_property_2 h_s_bound_3 h_10
  have h_s_apply_18 := s.base_change_compat_3 b h_apply_19 valuation_bound_16 apply_s_2
  have h_fderiv_eval_2 := s.alg_indep_order_char b h_field_property_2 fderiv_eval2_mv_polynomial h_fderiv fderiv_eval_2 h_fderiv_eval
    h_10
  have apply_bound := s.alg_indep_chain b apply_s_2 h_s_apply_18 h_fderiv_eval_2
  ⟨h_s_apply_10, h_s_apply_18, h_fderiv_eval_2, apply_bound, apply_s_2⟩

end bounded_height_framework.smooth_proper_integral_curve
