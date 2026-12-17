import Proofs.adelic_bounded_set_characterization
import Proofs.reduced_basis_valuation_3
import Proofs.dvr_valuation_reduced_basis
import Proofs.derivation_extension
import Proofs.transcendental_base_change
import Proofs.valued_field_element
import Proofs.prime_divisor_lift
import Proofs.valuation_ring_extension_7
import Proofs.valuation_adjoin_linear_independence
import Proofs.derivation_negation_rule
import Proofs.finrank_zero_module
import Proofs.nonneg_derivation_value
import Proofs.integral_closure_finitely_generated
import Proofs.unique_derivation_extension
import Proofs.derivation_triv_sq_zero_ext
import Proofs.derivation_kernel_field_2
import Proofs.frame_radical_valuation
import Proofs.z_adic_expansion
import Proofs.valuation_filtration_reduced_basis
import Proofs.laurent_series_valuation
import Proofs.valuation_support_result
import Proofs.adjoin_derivation_properties
import Proofs.galois_action_invariants
import Proofs.reduced_basis_valuation_inst
import Proofs.polynomial_valuation_decomposition
import Proofs.valuation_automorphism_action
import Proofs.five_valuation_hypotheses
import Proofs.prop_implication_chain_5
import Proofs.valuation_bound_membership
import Proofs.adjoin_finite_dimensional
import Proofs.trivial_prop_instance
import Proofs.laurent_vanishing_fraction
import Proofs.derivation_valuation_frame
import Proofs.valuation_ring_membership_3
import Proofs.divisor_degree_valuation
import Proofs.reduced_basis_valuation_4
import Proofs.valuation_axioms_implication
import Proofs.transcendental_finite_adjoin
import Proofs.valuation_ring_uniqueness
import Proofs.dvr_uniformizer_factorization
import Proofs.linear_form_ideal_product
import Proofs.prop_a_implication
import Proofs.neg_valuation_finiteness
import Proofs.valuation_transcendental_independence
import Proofs.valuation_ring_polynomial_extension
import Proofs.canonical_heights
import Proofs.height_module_properties
import Proofs.main_result_placeholder
import Proofs.rational_function_pole_frame
import Proofs.finsupp_single_reduction
import Proofs.kaehler_differential_lift_2
import Proofs.valuation_coeff_properties
import Proofs.prop_implication_pair
import Proofs.newton_polygon_coeff_properties
import Proofs.valuation_coefficients
import Proofs.complementary_submodule_projection
import Proofs.finitely_supported_sections
import Proofs.conj_prop_i_chain
import Proofs.dvr_valuation_rings
import Proofs.place_approximation_finsupp
import Proofs.divisor_valuation_adjoin_degree
import Proofs.laurent_series_coefficient
import Proofs.nilpotent_endomorphism_trace
import Proofs.tensor_domain_lifting
import Proofs.invariant_submodule_trace
import Proofs.kaehler_differential_map
import Proofs.valuation_subring_equiv
import Proofs.frobenius_valuation_chain
import Proofs.valuation_separating_points
import Proofs.mul_endomorphism_submodule
import Proofs.alg_closure_base_case
import Proofs.valuation_rational_funcs
import Proofs.valued_element_independence
import Proofs.transcendental_ideal_span

namespace bounded_height_framework.reduced_basis_valuation

theorem lattice_reduction_axioms_holds : conjecture_bundle_reduced_basis_valuation := by
  have h_transcendental_adjoin : transcendental_finite_adjoin := opaque_transcendental_finite_adjoin
  have h_unique_derivation_ext : unique_derivation_extension_char_zero := unique_derivation_extension_char_zero_consequence
  have h_derivation_ext : derivation_extension_transcendental_reduced_basis_valuation := derivation_extension_transcendental_asserted
  have alg_closed_condition : alg_closed_char_zero_rational_function_condition := base_case_algebraic_closure_condition
  have discrete_valuation : discrete_valuation_rings := main_result_95 h_transcendental_adjoin
  obtain ⟨h_valuation_ring_3, h_valuation_ring, h_val_component, h_val_ring, h_conj⟩ := valuation_ring_conjunction_holds discrete_valuation
  have h_approx_6 : valuation_residue_approximation := valuation_chain_implies_opaque_conclusion discrete_valuation h_transcendental_adjoin h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
  have h_positive_valuation : nonconstant_has_positive_valuation := four_hypotheses_to_opaque_holds discrete_valuation h_transcendental_adjoin h_valuation_ring_3 h_val_ring
  have infinitely_many_val : infinitely_many_valuations := five_hypotheses_to_opaque h_positive_valuation h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
  have h_indep_valuations : independent_valuations := discrete_valuation_rings_to_independent_valuations discrete_valuation h_valuation_ring_3 h_val_ring
  have strong_indep_valuations : strongly_independent_valuations := main_result_reduced_basis_valuation_3 h_indep_valuations h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
  have h_approx_3 : weak_approximation_existence := opaque_main_theorem_3 strong_indep_valuations h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_conj
  have valuation_degree_bound_3 : valuation_sum_bounded_by_degree := eight_hypotheses_imply_valuation_degree_bound h_approx_3 h_transcendental_adjoin h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
    h_conj h_approx_6
  have valuation_finite_support_2 : valuation_finite_support := main_result_129 valuation_degree_bound_3 h_valuation_ring_3 h_val_component
  have h_val_ring_implies : valuation_ring_implies_base := main_result_22 h_positive_valuation h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
  have h_val_mem : valuation_ring_membership_char := main_result_102 h_valuation_ring_3 h_valuation_ring h_val_component
  obtain ⟨conj_component_1, h_conj_2⟩ := eight_hypotheses_to_conjunction_main h_val_mem h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_conj h_approx_6
    h_val_ring_implies
  have h_linear_growth : linear_growth_of_divisor_rank := eleven_hypotheses_imply_opaque_existence h_transcendental_adjoin h_val_mem conj_component_1 h_conj_2 h_valuation_ring_3 h_valuation_ring h_val_component
    h_val_ring valuation_finite_support_2 h_approx_3
  have h_reduced_basis_valuation_2 : valuation_degree_formula_reduced_basis_valuation := main_theorem_result_2 h_linear_growth valuation_degree_bound_3 conj_component_1 h_conj_2 h_transcendental_adjoin valuation_finite_support_2 h_valuation_ring_3
  have h_val_sep : valuation_separation := implication_chain_of_six_propositions_reduced_basis_valuation h_reduced_basis_valuation_2 valuation_finite_support_2 h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
  have bounded_finrank : bounded_finrank_below := main_result_204 h_linear_growth h_reduced_basis_valuation_2 h_val_sep conj_component_1 h_conj_2 h_val_mem valuation_finite_support_2 h_valuation_ring_3
    h_valuation_ring h_val_component h_val_ring h_approx_3
  have h_val_degree_sub : valuation_degree_subtraction_formula := main_result_placeholder_reduced_basis_valuation_2 h_approx_3 conj_component_1 h_conj_2 h_val_mem h_valuation_ring_3 h_valuation_ring
    h_val_component h_val_ring h_conj h_approx_6
  have w_finrank_relation : uniform_finrank_degree_relation := main_implication_chain_result_4 h_val_degree_sub bounded_finrank conj_component_1 h_conj_2 h_val_sep h_val_mem h_approx_3 h_valuation_ring_3 h_valuation_ring
    h_val_component h_val_ring h_approx_6 h_conj
  have h_linear_ext : linear_map_extension_via_frame := main_result_reduced_basis_valuation_2 w_finrank_relation conj_component_1 h_conj_2 h_val_mem h_val_sep valuation_finite_support_2 h_valuation_ring_3
    h_valuation_ring h_val_component h_val_ring
  obtain ⟨h_reduced, h_valuation⟩ := main_result_instance_reduced_basis_valuation h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_approx_6 h_conj
  have h_uniformizer_embedding : uniformizer_embedding_laurent := opaque_implication_chain_6 h_reduced h_valuation h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
    h_approx_6
  have integral_closure_membership : integral_closure_membership_via_valuations_reduced_basis_valuation := prop_implication_chain_7_reduced_basis_valuation discrete_valuation h_indep_valuations h_positive_valuation h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
    h_transcendental_adjoin
  have derivation_unit_value : exists_derivation_unit_value := opaque_prop_implication_chain h_transcendental_adjoin h_unique_derivation_ext h_derivation_ext
  have h_derivation_scaling : derivation_scaling_by_unit_value := prop_implication_chain_9_instance h_transcendental_adjoin h_unique_derivation_ext
  have h_deriv_compat : derivation_compatibility_bound := main_implication_chain_holds_reduced_basis_valuation integral_closure_membership h_transcendental_adjoin derivation_unit_value h_valuation_ring_3 h_valuation_ring h_val_component
    h_val_ring h_approx_6 h_indep_valuations
  have h_coeff_formula : derivation_coefficient_formula_reduced_basis_valuation := prop_implication_chain_11_holds h_deriv_compat h_reduced h_valuation h_uniformizer_embedding
    derivation_unit_value h_derivation_scaling h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_approx_6
  have h_frame_support_finite : frame_support_finiteness := implication_chain_twelve_proof valuation_finite_support_2 h_reduced_basis_valuation_2 h_coeff_formula h_uniformizer_embedding h_derivation_scaling h_valuation_ring_3 h_valuation_ring
    h_val_component h_val_ring h_conj
  have frame_k_formula_2 : frame_K_formula := main_implication_chain_result_3 h_coeff_formula h_uniformizer_embedding h_derivation_scaling h_valuation_ring_3 h_conj h_frame_support_finite derivation_unit_value
    h_valuation_ring h_val_component h_val_ring
  have h_residue_indep : residue_independence_of_uniformizer := implication_chain_main_theorem h_uniformizer_embedding h_valuation h_reduced h_coeff_formula h_derivation_scaling
    derivation_unit_value h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_approx_6
  have h_frame_residue : frame_residue_transformation := main_result_60 h_derivation_scaling
  obtain ⟨h_main_result_2, h_main_theorem_result, term_zsvyje⟩ := main_theorem_12 h_uniformizer_embedding h_reduced h_valuation h_residue_indep
    frame_k_formula_2 h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_approx_6 h_conj
  have h_res_log_deriv : residue_logarithmic_derivative := conjunction_prop_b_established h_uniformizer_embedding h_reduced h_coeff_formula h_residue_indep h_derivation_scaling h_valuation_ring_3
    h_conj h_valuation_ring h_val_component h_val_ring
  have trace_decomposition : invariant_submodule_trace_decomposition := main_order_prop_12_result
  have commutator_trace_vanishes : commutator_trace_vanishing := main_theorem_implies_opaque_prop trace_decomposition
  have term_yodqve : frame_multiplication_commutator_formula := opaque_theorem_conj_prop_c trace_decomposition h_uniformizer_embedding h_reduced h_valuation h_coeff_formula
    h_derivation_scaling h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_approx_6 h_conj
  have h_residue_sum_zero : residue_sum_zero := implication_to_reduced_basis_valuation valuation_finite_support_2 commutator_trace_vanishes term_yodqve trace_decomposition w_finrank_relation h_val_ring_implies h_val_mem
    conj_component_1 h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_conj h_approx_3 h_frame_residue
  have h_frame_existence : frame_linear_form_existence := main_result_168 h_residue_sum_zero h_main_result_2 h_main_theorem_result h_frame_support_finite frame_k_formula_2 h_valuation_ring_3 h_valuation_ring
    h_val_component h_val_ring
  have valuation_chain : valuation_implication_chain := conj_prop_f_holds h_linear_ext h_frame_existence w_finrank_relation h_main_result_2 h_main_theorem_result term_zsvyje frame_k_formula_2
    h_val_mem h_approx_3 h_reduced h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_conj h_approx_6
  have h_degree_complement : frame_degree_complement_identity := implies_conj_prop_g valuation_chain w_finrank_relation h_frame_existence h_val_mem conj_component_1 h_main_result_2
    h_main_theorem_result term_zsvyje frame_k_formula_2 h_approx_3 h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_conj
  have h_frame_finrank_eq : frame_finrank_equality := main_result_55 derivation_unit_value h_derivation_scaling frame_k_formula_2 h_val_mem h_frame_support_finite h_coeff_formula
    h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_conj
  have h_linear_dim_growth : linear_dimension_growth := conj_prop_i_holds w_finrank_relation h_degree_complement h_frame_finrank_eq h_val_ring_implies h_val_mem
    conj_component_1 h_val_component
  have h_frame_rank : frame_canonical_rank_formula := conj_prop_j_holds h_linear_dim_growth h_val_ring_implies h_val_mem conj_component_1 h_val_component
  have h_neg_degree_module : negative_degree_trivial_module := conj_prop_k_instance h_val_sep valuation_finite_support_2 h_val_mem h_valuation_ring_3
  obtain ⟨conj_prop, h_conj_prop_2, h_conj_prop⟩ := conj_prop_l_holds h_linear_dim_growth h_frame_rank h_neg_degree_module conj_component_1 h_conj_2 h_val_mem
    h_val_sep valuation_finite_support_2 h_valuation_ring_3 derivation_unit_value infinitely_many_val
  have h_approx_extra_reg : approximation_with_one_extra_regular := valuation_finite_support_implies_conj_m valuation_finite_support_2 h_linear_dim_growth conj_prop h_approx_3 h_val_mem
    h_neg_degree_module h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring derivation_unit_value
  have h_sep_exists : separating_element_exists_reduced_basis_valuation := instance_reduced_basis_valuation_3 h_linear_dim_growth h_frame_rank conj_prop h_reduced_basis_valuation_2 h_val_mem h_val_sep valuation_finite_support_2 h_valuation_ring_3
    derivation_unit_value h_valuation_ring h_val_component h_val_ring
  have h_main_implications : frame_data_structure_transcendence_main_implications := prop_a_holds_reduced_basis_valuation h_val_mem h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
  have h_module_gen : module_generation_property_reduced_basis_valuation := prop_b_trivial h_main_implications h_linear_dim_growth conj_prop h_neg_degree_module h_val_mem conj_component_1 h_valuation_ring_3
    derivation_unit_value
  have h_place_structure : rational_function_place_structure := main_result_prop_c alg_closed_condition discrete_valuation h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
  have h_genus_zero_frame : rational_function_frame_genus_zero := prop_d_reduced_basis_valuation_3 alg_closed_condition h_place_structure h_frame_rank frame_k_formula_2 h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
    h_conj derivation_unit_value
  have scalar_tower_preserves : scalar_tower_preserves_structure := main_result_36 h_transcendental_adjoin
  have h_intermediate_field_2 : intermediate_field_structure := trivial_theorem_instance h_transcendental_adjoin
  have h_val_compat : valuation_compatibility_with_extension := main_result_one h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_conj
  have splitting_sum_eq : place_splitting_sum_equals_degree := main_result_245 h_val_compat h_reduced_basis_valuation_2 h_approx_extra_reg valuation_finite_support_2 h_val_ring_implies h_positive_valuation h_valuation_ring_3
    h_valuation_ring h_val_component h_val_ring
  have h_deriv_compat_2 : derivation_extension_compatibility_reduced_basis_valuation := main_result_89 h_val_compat splitting_sum_eq h_val_mem h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
    h_conj
  have norm_decomposes_valuations : norm_decomposes_as_sum_of_valuations := valuation_ring_main_result splitting_sum_eq h_val_compat integral_closure_membership h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_conj
    h_approx_6 h_approx_3
  have h_charpoly_factors : charpoly_factors_as_product_over_extended_places := main_result_176 splitting_sum_eq h_val_compat norm_decomposes_valuations integral_closure_membership h_approx_6 h_valuation_ring_3
    h_valuation_ring h_val_component h_val_ring h_approx_3
  have limit_closure_2 : limit_closure_of_admissible := opaque_sixteen_hypothesis_implication splitting_sum_eq h_val_compat h_frame_rank frame_k_formula_2 derivation_unit_value h_unique_derivation_ext h_frame_support_finite
    h_coeff_formula h_uniformizer_embedding h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_conj valuation_finite_support_2
  have full_field_result : ratio_of_frame_elements_generates_full_field := main_result_prop_o_reduced_basis_valuation h_linear_dim_growth h_frame_rank conj_prop h_conj_prop_2 h_intermediate_field_2 splitting_sum_eq h_val_compat
    limit_closure_2 h_reduced_basis_valuation_2 h_val_mem valuation_finite_support_2 h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
  have h_tensor_domain : tensor_product_self_is_domain := prop_p h_transcendental_adjoin
  have h_alg_closed_ext : existence_of_compatible_extension_to_alg_closed := transcendental_to_alg_closed_extension h_transcendental_adjoin
  have place_correspondence_3 : place_correspondence := main_result_228 discrete_valuation h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_conj
    integral_closure_membership h_positive_valuation h_val_compat
  have reduced_basis_valuation_2 : derivation_extension_reduced_basis_valuation := opaque_theorem_13 h_unique_derivation_ext h_derivation_ext
  have finrank_preservation_2 : finrank_preservation := main_theorem_implication_chain_reduced_basis_valuation reduced_basis_valuation_2 frame_k_formula_2 h_derivation_scaling h_val_ring h_valuation_ring_3 h_valuation_ring h_val_component
    h_conj h_approx_6 infinitely_many_val h_frame_support_finite h_reduced h_coeff_formula h_uniformizer_embedding place_correspondence_3 h_val_mem conj_component_1
    h_linear_dim_growth h_frame_rank conj_prop h_conj_2 derivation_unit_value
  have h_base_field_inv : base_field_invariance := opaque_implication_chain_reduced_basis_valuation_3 conj_prop infinitely_many_val finrank_preservation_2 reduced_basis_valuation_2
    place_correspondence_3 frame_k_formula_2 h_linear_dim_growth h_frame_support_finite derivation_unit_value
  have h_frame_compat : frame_place_compatibility := implication_chain_e_main_result h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring
  have h_frame_preserves : frame_preserves_structure := frame_transcendental_implication h_frame_compat h_transcendental_adjoin
  have h_galois_trans : galois_transitivity_on_places := prop_m_implication_chain_reduced_basis_valuation splitting_sum_eq h_val_compat h_approx_3 h_frame_compat norm_decomposes_valuations h_valuation_ring_3
    h_valuation_ring h_val_component h_val_ring
  have h_galois_valuation : galois_stabilizer_cardinality_and_ratio_uniqueness := main_result_instance h_galois_trans splitting_sum_eq h_val_compat h_frame_compat h_uniformizer_embedding h_valuation
    h_reduced h_valuation_ring_3 h_valuation_ring h_val_component h_val_ring h_approx_6
  exact
    { valuation_log_index_multiplicative_height_valuation_decompositio := h_valuation_ring_3
      multiplicative_to_additive_valuation := h_valuation_ring
      trivial_on_base := h_val_component
      valuation_ring_char := h_val_ring
      h_val_surjective := h_conj
      val_residue_approx := h_approx_6
      valuation_finite_support_3 := valuation_finite_support_2
      valuation_sep := h_val_sep
      valuation_ring_implies_base_2 := h_val_ring_implies
      infinitely_many_valuations_2 := infinitely_many_val
      derivation_negativity_degree := h_reduced_basis_valuation_2
      exists_derivation_unit := derivation_unit_value
      derivation_scaling_value := h_derivation_scaling
      h_finite_dim_7 := conj_component_1
      valuation_ring_membership := h_val_mem
      linear_dim_growth := h_linear_dim_growth
      rank_formula_3 := h_frame_rank
      rational_genus_zero := h_genus_zero_frame
      rational_place := h_place_structure
      uniformizer_embedding_laurent_2 := h_uniformizer_embedding
      coeff_nonvanishing := h_reduced
      partial_sum_coeff_recovery := h_valuation
      h_derivation_coeff_formula := h_coeff_formula
      residue_independence := h_residue_indep
      residue_frame := h_frame_residue
      residue_sum_zero_2 := h_residue_sum_zero
      residue_log_deriv := h_res_log_deriv
      dual_height_monotonicity_statement := valuation_chain
      weak_approximation := h_approx_3
      approx_one_extra_reg := h_approx_extra_reg
      place_split_sum_eq_deg := splitting_sum_eq
      valuation_compat_ext := h_val_compat
      valuation_conductor_inequality := limit_closure_2
      norm_decomp_sum_val := norm_decomposes_valuations
      charpoly_product_over_places := h_charpoly_factors
      galois_transitivity := h_galois_trans
      inertia := h_galois_valuation
      integral_closure_membership_2 := integral_closure_membership
      onepoint_action := h_main_implications
      frame_ratio_gen_field := full_field_result
      alg_closed_ext := h_alg_closed_ext
      tensor_domain_section := h_tensor_domain
      base_field_invariance_2 := h_base_field_inv
      place_correspondence_2 := place_correspondence_3
      finrank_preserved := finrank_preservation_2
      derivation_ext_reduced := reduced_basis_valuation_2
      frame_place_compat := h_frame_compat
      frame_preserves := h_frame_preserves
      frame_k_formula := frame_k_formula_2
      scalar_tower_preserves_2 := scalar_tower_preserves
      intermediate_field := h_intermediate_field_2
      h_frame_map_linearity := h_main_result_2
      frame_vanishing_2 := h_main_theorem_result
      frame_eval_formula := term_zsvyje
      neg_degree_trivial := h_neg_degree_module
      finrank_degree := conj_prop
      rank_decrease := h_conj_prop_2
      rank_upper_bound_2 := h_conj_prop
      separating_element_exists := h_sep_exists
      module_gen_prop := h_module_gen
      reduced_basis_compat := h_deriv_compat_2
      unique_derivation_ext := h_unique_derivation_ext
      transcendental_reduced_basis := h_derivation_ext }

end bounded_height_framework.reduced_basis_valuation
