import Proofs.unramified_specialization

namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2

structure basic_structure : Prop extends core_hypotheses_bundle where
  cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound
  main_hypotheses_bundle : Field.main_hypotheses_bundle_main_approximation_theorem
  has_neg_order_element : Field.has_negative_order_element
  cardinality_delta_norm_bounds : Field.is_integrally_closed_with_division
  quotient_trdeg : Field.quotient_trdeg_lemmas
  expansion : Field.hasse_deriv_factorization
  herbrand_dim_formula : Field.herbrand_dimension_formula_2.herbrand_dimension_formula

structure extended_structure_field_extension_valuation : Prop extends basic_structure where
  conjecture_main_props : conjecture_main_properties
  valuation_props : dedekind_valuation_properties
  eval_homogeneous_component_vanishes : uniformly_bounded_params
  transcendental_valuation : transcendental_valuation_structure
  ramification_filtration : valuation_transfer_main
  independent' : modular_pairing_condition
  herbrand_dim : herbrand_dimension_formula
  lift_convexity_shift : short_element_data
  generator' : existence_monic_witness
  deriv_val_crit : derivative_valuation_criterion
  trace_pairing_inj : trace_pairing_injectivity
  field_valuation_2 : herbrand_rank_characterization_field_extension_valuation_2
  smooth_algebras_map : smooth_algebras_and_standard_smooth_map
  geometric_structure_bundle_2 : geometric_structure_bundle
  preserves_trans_degree : pushout_preserves_transcendence_and_degree
  field_ext_valuation_10 : transfer_of_property_field_extension_valuation
  number_field_compositum_3 : number_field_compositum
  place_bounds : reduced_matrix_place_bounds
  closure_properties : hydra_step_closure_properties
  trans_degree_bound : transcendental_element_degree_bound_field_extension_valuation
  power_degree_formula_2 : power_degree_formula
  valuation_embeddings : discrete_valuation_rings_and_embeddings
  bivariate_poly_2 : surjective_ring_hom_preserves_transcendence
  matrix_power_relation_2 : wedge_base_change
  valuation_hom_prop : valuation_ring_homomorphism_property
  valuation_extension : valuation_subring_units_and_extensions
  noetherian_integrally_closed : noetherian_integrally_closed_transcendental
  etal_specialization : etal_specialization_property
  covering_height_data : covering_data_structure_derivation_height_main
  adic_completion_exists_2 : adic_completion_exists
  bounded' : bounded_height_number_field_structure
  l_analytic : l_function_analytic
  subalgebra_integrality_propagation : local_kahler_spanning
  adjoin_torsion_free : adjoin_torsion_free_property
  fiber_extension_valuation : structure_nonempty_property
  h_good_hypothesis_2 : good_hypothesis
  subalg_image_prop : subalgebra_image_property
  over_valuation_subring_2 : germ_structure_exists
  structure_uniqueness_property : finite_separation_property
  vanishing_height : derivative_eval_index_type
  match' : inverse_approximation_property
  cone_trunc_ext : span_intersection_property
  simul_approx_prop : simultaneous_approximation_property_field_extension_valuation
  entropy_structure_3 : entropy_structure
  padic_integrality_2 : padic_integrality
  dimension' : quotient_trdeg_lemmas
  h_witness_exists_2 : transcendental_element_has_nonempty_witness
  transcendental_sum_eq : transcendental_sum_equals_finrank_and_derivation_lift
  valuation_subring_determined : configuration_valuation_subring_determined
  discriminant_arithmetic_2 : derivation_integral_closure
  adjoin_root_preservation : adjoin_root_family_preservation
  adjoin_root_inj_irred : adjoin_root_injectivity_and_irreducibility
  subring_uniqueness : valuation_subring_uniqueness_from_adjoin_root
  config_lattice_well_founded_2 : configuration_lattice_is_well_founded
  derive' : derivation_nondegeneracy
  derivation_image_preserves_ideal : derivation_image_preserves_opaque_ideal
  base_degree_dominates : valuation_bound_and_surjectivity
  is_orthogonal_2 : is_fixed_by_group_element
  subring_membership_iff : valuation_subring_membership_iff_finite_place_le_one_field_extension_valuation_2
  reduction_bounds : reduction_data_structure_perturbed_var_map_bounds
  formal_smoothness : formal_smoothness_dvr_valuation
  valuation_subring_separation_zariski_covering_transcendence : special_inverse_set
  sections' : divisor_class_properties
  tale_chart_data_2 : tale_chart_data
  variety_covering : property_existence
  dvr_faltings : dvr_uniformizer_and_faltings
  smooth_rel_dim1_property_2 : smooth_rel_dim1_property
  valuation_local_props : curve_valuation_bijection
  alg_lift : algebraic_element_lifts
  opaque_main_result_conclusion : number_field_p_adic_transfer
  intersection_decomp : intersection_subalgebra_decomposition
  extends_embedding_to_complex : main_implication_framework
  hahn_series_valuation : pair_property_adjoin_ratios
  localization_away_3 : integral_closure_sup_open_immersion
  dual_basis_matrix : approximation_data_dual_basis_matrix_structure
  cover_base_sep_val : cover_base_separated_field_extension_valuation_3
  valuative_lift : proper_smooth_transfer
  localization_integral_closure_2 : valuation_pullback_existence
  integrality_and_tensor_domain_lemmas_2 : integrality_and_tensor_domain_lemmas
  opens_range_smoothness : transcendental_canonical_model
  computation_structure_2 : computation_structure
  words' : hypothesis_bundle_cocycle_weight_difference
  valuation_subring_coatom_2 : valuation_subring_coatom
  shear_det : curve_existence
  complexity_field_ext_val : bounded_complexity_property_field_extension_valuation_3
  valuation_framework : finite_place_correspondence
  counting_height_spectrum : counting_function_height_spectrum

theorem valuation_subring_axioms.before (s : valuation_subring_axioms) (f : basic_structure) : extended_structure_field_extension_valuation :=
  have e := f.tocore_hypotheses_bundle
  have conjecture_main_props := s.main_hypotheses_imply_separation_shift_injectivity e
  have valuation_props := s.dedekind_val_props
  have eval_homogeneous_component_vanishes := s.integrability_implies_uniform_bounded_params_field_extension_val valuation_props
  have transcendental_valuation := s.valuation_implies e conjecture_main_props valuation_props
  have ramification_filtration := s.dedekind_valuation_impl transcendental_valuation valuation_props
  have independent' := s.dedekind_implies_modular valuation_props eval_homogeneous_component_vanishes ramification_filtration
  have herbrand_dim := s.full_chain_implies_construction_2 e conjecture_main_props transcendental_valuation ramification_filtration
  have lift_convexity_shift := s.lift_implies_base_prop e conjecture_main_props transcendental_valuation
  have generator' := s.intermediate_eval e conjecture_main_props transcendental_valuation valuation_props eval_homogeneous_component_vanishes ramification_filtration
  have deriv_val_crit := s.derivative_criterion conjecture_main_props ramification_filtration
  have trace_pairing_inj := s.valuation_trace_equiv e conjecture_main_props transcendental_valuation valuation_props generator' deriv_val_crit
  have field_valuation_2 := s.valuation_lift_trace_implies_herbrand_rank_characterization_2 conjecture_main_props transcendental_valuation independent' herbrand_dim lift_convexity_shift trace_pairing_inj
  have smooth_algebras_map := s.dedekind_implies_smooth conjecture_main_props valuation_props ramification_filtration
  have geometric_structure_bundle_2 := s.f_tensor_domain_implies conjecture_main_props
  have preserves_trans_degree := s.h_pushout_implication conjecture_main_props geometric_structure_bundle_2
  have field_ext_valuation_10 := s.prop_h_transfer e transcendental_valuation field_valuation_2 smooth_algebras_map preserves_trans_degree
  have number_field_compositum_3 := s.number_field_compositum_2
  have place_bounds := s.valuation_subring_separation transcendental_valuation valuation_props eval_homogeneous_component_vanishes ramification_filtration herbrand_dim
  have closure_properties := s.valuation_norm_equiv ramification_filtration
  have trans_degree_bound := s.trans_degree_bound_impl e conjecture_main_props transcendental_valuation ramification_filtration place_bounds closure_properties
  have power_degree_formula_2 := s.prop_l_power_degree_formula_implication_2 e conjecture_main_props transcendental_valuation
  have valuation_embeddings := s.dvr_embeddings
  have bivariate_poly_2 := s.bounded_bivariate_poly
  have matrix_power_relation_2 := s.matrix_power_relation
  have valuation_hom_prop := s.valuation_ring_hom_prop
  have valuation_extension := s.specialization_implication e field_valuation_2 preserves_trans_degree field_ext_valuation_10 bivariate_poly_2 valuation_hom_prop
  have noetherian_integrally_closed := s.noetherian_integrally_closed_transcendental_2
  have etal_specialization := s.etal_specialization_property_2
  have covering_height_data := s.covering_height_main
  have adic_completion_exists_2 := s.adic_completion_exists_3
  have bounded' := s.bounded_height_struct_2
  have l_analytic := s.prop_field_ext_val adic_completion_exists_2 bounded'
  have subalgebra_integrality_propagation := s.subalg_integrality
  have adjoin_torsion_free := s.prop_field_ext_val_2 noetherian_integrally_closed etal_specialization
  have fiber_extension_valuation := s.field_ext_valuation_6 noetherian_integrally_closed etal_specialization valuation_hom_prop
  have h_good_hypothesis_2 := s.order_nonvanishing noetherian_integrally_closed etal_specialization valuation_hom_prop
  have subalg_image_prop := s.subalg_image h_good_hypothesis_2 etal_specialization valuation_hom_prop
  have over_valuation_subring_2 := s.prop_germ_exists valuation_props noetherian_integrally_closed valuation_hom_prop adjoin_torsion_free h_good_hypothesis_2 subalg_image_prop
  have structure_uniqueness_property := s.degree_bounds_derivs h_good_hypothesis_2
  have vanishing_height := s.field_extension_valuation_3 transcendental_valuation ramification_filtration valuation_hom_prop h_good_hypothesis_2
  have match' := s.prop_f_field_ext_val transcendental_valuation ramification_filtration valuation_props eval_homogeneous_component_vanishes adjoin_torsion_free
  have cone_trunc_ext := s.field_extension_valuation transcendental_valuation valuation_props valuation_hom_prop structure_uniqueness_property vanishing_height match'
  have simul_approx_prop := s.field_ext_valuation_5 conjecture_main_props transcendental_valuation l_analytic subalgebra_integrality_propagation match' cone_trunc_ext
  have entropy_structure_3 := s.field_ext_valuation_9 conjecture_main_props transcendental_valuation ramification_filtration h_good_hypothesis_2 valuation_hom_prop simul_approx_prop
  have padic_integrality_2 := s.field_extension_val geometric_structure_bundle_2 noetherian_integrally_closed adic_completion_exists_2 bounded' h_good_hypothesis_2
  have dimension' := s.prop_k_valuation h_good_hypothesis_2 valuation_hom_prop padic_integrality_2
  have h_witness_exists_2 := s.field_ext_valuation_7 ramification_filtration h_good_hypothesis_2 valuation_hom_prop over_valuation_subring_2 vanishing_height entropy_structure_3
  have transcendental_sum_eq := s.field_extension_valuation_2 e conjecture_main_props closure_properties power_degree_formula_2 h_good_hypothesis_2 vanishing_height entropy_structure_3 dimension'
  have valuation_subring_determined := s.field_ext_valuation_4 conjecture_main_props structure_uniqueness_property entropy_structure_3 h_witness_exists_2 transcendental_sum_eq
  have discriminant_arithmetic_2 := s.discriminant_arithmetic
  have adjoin_root_preservation := s.adjoin_root_family_preservation_2
  have adjoin_root_inj_irred := s.field_ext_valuation_3 geometric_structure_bundle_2 preserves_trans_degree discriminant_arithmetic_2 adjoin_root_preservation
  have subring_uniqueness := s.field_ext_valuation_2 valuation_hom_prop discriminant_arithmetic_2 adjoin_root_inj_irred valuation_subring_determined
  have config_lattice_well_founded_2 := s.config_lattice_well_founded valuation_hom_prop h_good_hypothesis_2 subring_uniqueness
  have derive' := s.main_conjecture_implication_2 valuation_props covering_height_data valuation_hom_prop adjoin_torsion_free h_good_hypothesis_2
  have derivation_image_preserves_ideal := s.germ_derivation_impl over_valuation_subring_2 derive'
  have base_degree_dominates := s.valuation_bound_surj_impl conjecture_main_props field_valuation_2 adjoin_torsion_free dimension' derive' derivation_image_preserves_ideal
  have is_orthogonal_2 := s.long_implication_chain_e_2 conjecture_main_props field_valuation_2 trans_degree_bound power_degree_formula_2 bivariate_poly_2 dimension' h_witness_exists_2
    transcendental_sum_eq config_lattice_well_founded_2 base_degree_dominates
  have subring_membership_iff := s.valuation_subring_iff
  have reduction_bounds := s.genus_place_bound_impl field_valuation_2 fiber_extension_valuation h_good_hypothesis_2 is_orthogonal_2 subring_membership_iff
  have formal_smoothness := s.smooth_integral_closure_implication_2 e transcendental_valuation field_valuation_2 smooth_algebras_map
  have valuation_subring_separation_zariski_covering_transcendence := s.special_inverse
  have sections' := s.cone_existence_at_bound
  have tale_chart_data_2 := s.chart_data
  have variety_covering := s.h_alg_indep_15 valuation_subring_separation_zariski_covering_transcendence sections' tale_chart_data_2
  have dvr_faltings := s.dvr_uniformizer
  have smooth_rel_dim1_property_2 := s.open_immersion_dim1 dvr_faltings
  have valuation_local_props := s.valuation_chain_six_hypotheses_2 valuation_props etal_specialization noetherian_integrally_closed valuation_subring_separation_zariski_covering_transcendence sections' tale_chart_data_2
  have alg_lift := s.algebraic_lift
  have opaque_main_result_conclusion := s.base_case_preserves_complexity valuation_local_props
  have intersection_decomp := s.dedekind_chain_decomposition valuation_props ramification_filtration sections' valuation_local_props
  have extends_embedding_to_complex := s.curve_bijection_implies_deriv valuation_local_props
  have hahn_series_valuation := s.deriv_implies_transition extends_embedding_to_complex
  have localization_away_3 := s.localization_away_2
  have dual_basis_matrix := s.chain_step_4 localization_away_3
  have cover_base_sep_val := s.valuation_condition_2
  have valuative_lift := s.h_integral_closure_implies_cover localization_away_3 cover_base_sep_val
  have localization_integral_closure_2 := s.h_integral_closure localization_away_3
  have integrality_and_tensor_domain_lemmas_2 := s.tensor_implies_integrality geometric_structure_bundle_2
  have opens_range_smoothness := s.implies_canonical_model e conjecture_main_props transcendental_valuation smooth_algebras_map valuative_lift integrality_and_tensor_domain_lemmas_2
  have computation_structure_2 := s.transition_implies_classification hahn_series_valuation
  have words' := s.valuation_lifts_curve field_valuation_2 valuation_local_props alg_lift opaque_main_result_conclusion
  have valuation_subring_coatom_2 := s.dvr_implies_rational ramification_filtration valuation_embeddings sections' valuation_local_props opaque_main_result_conclusion
  have shear_det := s.uniform_domain_implies_curve dual_basis_matrix opens_range_smoothness
  have complexity_field_ext_val := s.herbrand_decomp_complexity field_valuation_2 intersection_decomp hahn_series_valuation dual_basis_matrix opens_range_smoothness words'
  have valuation_framework := s.finite_place_corr reduction_bounds formal_smoothness variety_covering dvr_faltings smooth_rel_dim1_property_2 hahn_series_valuation dual_basis_matrix
    valuative_lift localization_integral_closure_2 opens_range_smoothness words'
  have counting_height_spectrum := s.field_ext_valuation_11 field_valuation_2 matrix_power_relation_2 words' valuation_subring_coatom_2 shear_det valuation_framework subring_membership_iff
  ⟨f, conjecture_main_props, valuation_props, eval_homogeneous_component_vanishes, transcendental_valuation, ramification_filtration, independent', herbrand_dim, lift_convexity_shift, generator', deriv_val_crit,
    trace_pairing_inj, field_valuation_2, smooth_algebras_map, geometric_structure_bundle_2, preserves_trans_degree, field_ext_valuation_10, number_field_compositum_3, place_bounds, closure_properties,
    trans_degree_bound, power_degree_formula_2, valuation_embeddings, bivariate_poly_2, matrix_power_relation_2, valuation_hom_prop, valuation_extension, noetherian_integrally_closed,
    etal_specialization, covering_height_data, adic_completion_exists_2, bounded', l_analytic, subalgebra_integrality_propagation, adjoin_torsion_free, fiber_extension_valuation, h_good_hypothesis_2,
    subalg_image_prop, over_valuation_subring_2, structure_uniqueness_property, vanishing_height, match', cone_trunc_ext, simul_approx_prop, entropy_structure_3, padic_integrality_2, dimension',
    h_witness_exists_2, transcendental_sum_eq, valuation_subring_determined, discriminant_arithmetic_2, adjoin_root_preservation, adjoin_root_inj_irred, subring_uniqueness,
    config_lattice_well_founded_2, derive', derivation_image_preserves_ideal, base_degree_dominates, is_orthogonal_2, subring_membership_iff, reduction_bounds, formal_smoothness, valuation_subring_separation_zariski_covering_transcendence,
    sections', tale_chart_data_2, variety_covering, dvr_faltings, smooth_rel_dim1_property_2, valuation_local_props, alg_lift, opaque_main_result_conclusion,
    intersection_decomp, extends_embedding_to_complex, hahn_series_valuation, localization_away_3, dual_basis_matrix, cover_base_sep_val, valuative_lift, localization_integral_closure_2, integrality_and_tensor_domain_lemmas_2,
    opens_range_smoothness, computation_structure_2, words', valuation_subring_coatom_2, shear_det, complexity_field_ext_val, valuation_framework, counting_height_spectrum⟩

def prop_def_1 : Prop := extended_structure_field_extension_valuation → transcendental_degree_condition
def prop_def_2 : Prop := extended_structure_field_extension_valuation → transcendental_degree_condition → perfect_field_valuation_transfer
def prop_def_3 : Prop := extended_structure_field_extension_valuation → transcendental_degree_condition → structure_equivalence_section_bundle_quotient
def prop_def_4_field_extension_valuation : Prop := extended_structure_field_extension_valuation → smooth_integral_closure_property
def prop_def_5 : Prop := extended_structure_field_extension_valuation → residue_field_valuation_preservation
def prop_def_6 : Prop := extended_structure_field_extension_valuation → transcendental_degree_condition → valuation_ring_adjoin_property_field_extension_valuation_2
def prop_def_7 : Prop := extended_structure_field_extension_valuation → existence_of_approximation_data_field_extension_valuation
def extended_structure_implies_unique_approximation : Prop := extended_structure_field_extension_valuation → unique_approximation_property_field_extension_valuation
def extended_structure_implies_valuation_subring_approximation : Prop := extended_structure_field_extension_valuation → existence_of_approximation_data_field_extension_valuation → unique_approximation_property_field_extension_valuation → valuation_subring_approximation_condition
def extended_structure_implies_subalgebra_approximation : Prop := extended_structure_field_extension_valuation → existence_of_approximation_data_field_extension_valuation → unique_approximation_property_field_extension_valuation → valuation_subring_approximation_condition → approximation_by_subalgebra_element_field_extension_valuation
def extended_structure_implies_formally_unramified : Prop := extended_structure_field_extension_valuation → formally_unramified_criterion
def prop_implication_e_field_extension_valuation : Prop := extended_structure_field_extension_valuation → existence_of_approximation_data_field_extension_valuation → valuation_subring_approximation_condition → approximation_by_subalgebra_element_field_extension_valuation → formally_unramified_criterion → valuation_data_implies_property
def prop_implication_f_field_extension_valuation_3 : Prop := extended_structure_field_extension_valuation → transcendental_degree_condition → structure_equivalence_section_bundle_quotient → residue_field_valuation_preservation → valuation_ring_adjoin_property_field_extension_valuation_2 → valuation_data_implies_property → valuation_transfer_with_adjoin
def prop_implication_g_field_extension_valuation_2 : Prop := extended_structure_field_extension_valuation → structure_equivalence_section_bundle_quotient → smooth_integral_closure_property → valuation_ring_adjoin_property_field_extension_valuation_2 → ideal_valuation_correspondence
def prop_implication_h_field_extension_valuation : Prop := extended_structure_field_extension_valuation → transcendental_degree_condition → valuation_subring_existence_from_smooth
def prop_implication_i_field_extension_valuation : Prop := extended_structure_field_extension_valuation → valuation_ring_adjoin_property_field_extension_valuation_2 → valuation_subring_existence_from_smooth → valuation_subring_integral_criterion
def prop_implication_j_field_extension_valuation : Prop := extended_structure_field_extension_valuation → formally_unramified_iff_discriminant_unit
def prop_implication_k_field_extension_valuation : Prop := extended_structure_field_extension_valuation → perfect_field_valuation_transfer → structure_equivalence_section_bundle_quotient → valuation_ring_adjoin_property_field_extension_valuation_2 → valuation_subring_adjoin_correspondence
def prop_implication_l_field_extension_valuation : Prop := extended_structure_field_extension_valuation → perfect_field_valuation_transfer → formally_unramified_iff_discriminant_unit → valuation_subring_adjoin_correspondence → monic_divisibility_valuation_equivalence
def prop_implication_m_field_extension_valuation : Prop := extended_structure_field_extension_valuation → resolution_approximation_system
def theorem_type_6 : Prop := extended_structure_field_extension_valuation → vanishing_at_points
def prop_implication_o_field_extension_valuation : Prop := extended_structure_field_extension_valuation → integral_model_function_field_iso
def prop_implication_p_field_extension_valuation : Prop := extended_structure_field_extension_valuation → smooth_proper_etale_subalgebra_existence
def implies_conclusion_a : Prop := extended_structure_field_extension_valuation → transcendental_pullback_existence
def implies_conclusion_b : Prop := extended_structure_field_extension_valuation → valuation_subring_prime_spectrum_characterization
def implies_conclusion_c : Prop := extended_structure_field_extension_valuation → tale_closed_immersion_factorization
def implies_multi_hypothesis_a_field_extension_valuation_2 : Prop := extended_structure_field_extension_valuation → valuation_transfer_with_adjoin → vanishing_at_points → integral_model_function_field_iso → smooth_proper_etale_subalgebra_existence → pair_property_implies_valuation_condition
def implies_multi_hypothesis_a_field_extension_valuation_3 : Prop := extended_structure_field_extension_valuation → transcendental_degree_condition → smooth_integral_closure_property → valuation_ring_adjoin_property_field_extension_valuation_2 → vanishing_at_points → transcendental_pullback_existence → valuation_subring_prime_spectrum_characterization →
  tale_closed_immersion_factorization → valuation_condition_implies_pair_property
def implies_multi_hypothesis_b : Prop := extended_structure_field_extension_valuation → transcendental_degree_condition → vanishing_at_points → pair_existence_statement
def implies_multi_hypothesis_c : Prop := extended_structure_field_extension_valuation → transcendental_degree_condition → vanishing_at_points → pair_construction_statement
def implies_multi_hypothesis_d : Prop := extended_structure_field_extension_valuation → transcendental_degree_condition → vanishing_at_points → prime_approximation_evaluation
def implies_multi_hypothesis_e_field_extension_valuation_3 : Prop := extended_structure_field_extension_valuation → perfect_field_valuation_transfer → vanishing_at_points → pair_existence_statement → pair_construction_statement → separable_polynomial_pair_statement
def implies_multi_hypothesis_f : Prop := extended_structure_field_extension_valuation → ideal_valuation_correspondence → valuation_subring_integral_criterion → perfect_field_valuation_transfer → monic_divisibility_valuation_equivalence → vanishing_at_points → pair_property_implies_valuation_condition →
  valuation_condition_implies_pair_property → valuation_ring_pair_statement
def implies_multi_hypothesis_g : Prop := extended_structure_field_extension_valuation → structure_equivalence_section_bundle_quotient → valuation_condition_implies_pair_property → valuation_ring_pair_statement → p_adic_lift_statement

structure conjunction_of_all_conditions : Prop where
  quotient_prop_def : prop_def_1
  prop_def_4 : prop_def_2
  prop_def_3_2 : prop_def_3
  prop_def_4_field_ext_val : prop_def_4_field_extension_valuation
  h_prop_8 : prop_def_5
  prop_def_6_2 : prop_def_6
  prop_def : prop_def_7
  unique_approx : extended_structure_implies_unique_approximation
  implies_valuation_approx : extended_structure_implies_valuation_subring_approximation
  subalg_approximation : extended_structure_implies_subalgebra_approximation
  implies_formally_unramified : extended_structure_implies_formally_unramified
  field_ext_valuation_8 : prop_implication_e_field_extension_valuation
  field_ext_valuation_12 : prop_implication_f_field_extension_valuation_3
  gf_val_implication : prop_implication_g_field_extension_valuation_2
  field_ext_valuation_imp : prop_implication_h_field_extension_valuation
  field_ext_valuation : prop_implication_i_field_extension_valuation
  prop_implication_j_field_ext_val : prop_implication_j_field_extension_valuation
  ramification_case : prop_implication_k_field_extension_valuation
  valuation_implication_2 : prop_implication_l_field_extension_valuation
  field_valuation_implication : prop_implication_m_field_extension_valuation
  theorem_type_six : theorem_type_6
  h_field_valuation : prop_implication_o_field_extension_valuation
  field_extension_valuation_4 : prop_implication_p_field_extension_valuation
  implies_conclusion_a_2 : implies_conclusion_a
  implies_conclusion_b_2 : implies_conclusion_b
  implies_conclusion : implies_conclusion_c
  implies_field_valuation : implies_multi_hypothesis_a_field_extension_valuation_2
  h_valuation_ext : implies_multi_hypothesis_a_field_extension_valuation_3
  implies_multi_hyp_b : implies_multi_hypothesis_b
  implies_multi_hypothesis : implies_multi_hypothesis_c
  implies_multi_hyp_d : implies_multi_hypothesis_d
  implies_field_extension_valuation : implies_multi_hypothesis_e_field_extension_valuation_3
  implies_multi_hyp : implies_multi_hypothesis_f
  implies_multi_hyp_2 : implies_multi_hypothesis_g

structure conclusion_bundle_structure : Prop where
  pair_existence_statement_theorem : pair_existence_statement
  pair_construction_statement_theorem : pair_construction_statement
  values : prime_approximation_evaluation
  separable_polynomial_pair_statement_theorem : separable_polynomial_pair_statement
  valuation_ring_pair_statement_theorem : valuation_ring_pair_statement
  curve_valuation_statement_theorem : p_adic_lift_statement
  weighted_indicator_product : resolution_approximation_system

theorem conjunction_of_all_conditions.top (s : conjunction_of_all_conditions) (b : extended_structure_field_extension_valuation) : conclusion_bundle_structure :=
  have s_applied_b_3 := s.quotient_prop_def b
  have s_bound_b := s.prop_def_4 b s_applied_b_3
  have s_applied_9 := s.prop_def_3_2 b s_applied_b_3
  have h_s_apply_b := s.prop_def_4_field_ext_val b
  have h_apply_28 := s.h_prop_8 b
  have h_apply_13 := s.prop_def_6_2 b s_applied_b_3
  have apply_bound_2 := s.prop_def b
  have apply_result := s.unique_approx b
  have h_applied_26 := s.implies_valuation_approx b apply_bound_2 apply_result
  have h_s_apply_15 := s.subalg_approximation b apply_bound_2 apply_result h_applied_26
  have h_s_apply_13 := s.implies_formally_unramified b
  have h_s_apply_11 := s.field_ext_valuation_8 b apply_bound_2 h_applied_26 h_s_apply_15 h_s_apply_13
  have s_applied_2 := s.field_ext_valuation_12 b s_applied_b_3 s_applied_9 h_apply_28 h_apply_13 h_s_apply_11
  have h_s_applied_3 := s.gf_val_implication b s_applied_9 h_s_apply_b h_apply_13
  have h_apply_29 := s.field_ext_valuation_imp b s_applied_b_3
  have apply_s_bound := s.field_ext_valuation b h_apply_13 h_apply_29
  have h_b := s.prop_implication_j_field_ext_val b
  have s_applied_12 := s.ramification_case b s_bound_b s_applied_9 h_apply_13
  have h_s_application := s.valuation_implication_2 b s_bound_b h_b s_applied_12
  have h_s_applied_to_b := s.field_valuation_implication b
  have h_s_apply_14 := s.theorem_type_six b
  have s_b_val := s.h_field_valuation b
  have h_s_apply_5 := s.field_extension_valuation_4 b
  have apply_property := s.implies_conclusion_a_2 b
  have h_applied_bound := s.implies_conclusion_b_2 b
  have h_applied_19 := s.implies_conclusion b
  have s_apply_result_3 := s.implies_field_valuation b s_applied_2 h_s_apply_14 s_b_val h_s_apply_5
  have sized_result := s.h_valuation_ext b s_applied_b_3 h_s_apply_b h_apply_13 h_s_apply_14 apply_property h_applied_bound h_applied_19
  have h_s_result_2 := s.implies_multi_hyp_b b s_applied_b_3 h_s_apply_14
  have weight_bound_4 := s.implies_multi_hypothesis b s_applied_b_3 h_s_apply_14
  have values' := s.implies_multi_hyp_d b s_applied_b_3 h_s_apply_14
  have h_s_apply_16 := s.implies_field_extension_valuation b s_bound_b h_s_apply_14 h_s_result_2 weight_bound_4
  have s_3 := s.implies_multi_hyp b h_s_applied_3 apply_s_bound s_bound_b h_s_application h_s_apply_14 s_apply_result_3
    sized_result
  have h_step_3 := s.implies_multi_hyp_2 b s_applied_9 sized_result s_3
  ⟨h_s_result_2, weight_bound_4, values', h_s_apply_16, s_3, h_step_3, h_s_applied_to_b⟩

end bounded_height_framework.smooth_proper_integral_curve
