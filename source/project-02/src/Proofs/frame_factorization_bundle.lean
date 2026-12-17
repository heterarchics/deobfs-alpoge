import Proofs.valuation_approximation_classification
import Proofs.valuation_approximation_uniform

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open scoped NNReal

structure valuation_subring_axioms : Prop where
  val_ext_alias : valuation_extension_property_alias_valuation_main_theorems
  transcendental_valuation_characterization_alias_2 : transcendental_valuation_characterization_alias
  ext_implies_approx : extension_implies_approximation
  extension_implies_transc : extension_implies_transcendental_extension
  valuation_ext : algebraic_valuation_extension_alias
  valuation_comp_alias : valuation_composition_property_alias
  chain_implies_conclusion : main_hypothesis_chain_implies_conclusion
  approx_from_main : approximation_from_main_hypotheses
  extension_from_approximation_2 : extension_from_approximation
  transcendental_from_extension_2 : transcendental_from_extension
  lift_implies_base_prop_2 : configuration_from_hypotheses
  sep_approx_chain : separation_from_approximation
  galois_extension : galois_extension_from_separation
  field_main_implication : general_extension_from_hypotheses_valuation_residue_field_approximation_3
  valuation_ring_implication_6 : valuation_ring_implication_a
  valuation_residue_approx_5 : valuation_ring_implication_b_valuation_residue_field_approximation_2
  valuation_ring_implication_2 : valuation_ring_implication_c
  valuation_residue_approx_2 : valuation_ring_implication_d_valuation_residue_field_approximation_3
  val_ring_imp_e : valuation_ring_implication_e
  local_implication_double_c_2 : local_implication_double_c
  height_house_bound : implies_fg_condition
  valuation_ring_implication_5 : valuation_ring_implication_h_valuation_residue_field_approximation
  norm_implies_integral : norm_product_implies_integral_closure
  bounded_module : bounded_module_from_four_hypotheses
  finite_module_from_hypotheses_2 : finite_module_from_hypotheses
  h_integral_element_2 : integral_element_from_five_hypotheses
  val_ext_from_hyp : valuation_extension_from_hypotheses
  tensor_smooth_lifting : valuation_boundedness_from_six_hypotheses_valuation_residue_field_approximation_3
  norm_product_formula_alias_valuation_residue_field_approximation : norm_product_formula_alias_valuation_residue_field_approximation_3
  norm_product_transcendental : norm_product_implies_transcendental_divisibility
  chain_four : prop_hypothesis_chain_four
  norm_factorization_implication : norm_factorization_implication_valuation_residue_field_approximation_3
  root_mult_implies : root_multiplicity_formula_implication
  valuation_root_impl : valuation_root_multiplicity_implication_valuation_residue_field_approximation_3
  lattice_implies_separating : lattice_axioms_implies_separating_functionals
  degree_additivity_implication_2 : degree_additivity_implication
  degree_bounds_partials : prop_separation
  ring_hom_ext_prop : ring_homomorphism_extension_prop
  approximation_classification : approximation_classification_chain
  partial_fraction_chain : partial_fraction_decomposition_chain
  perturbation_chain : perturbation_property_chain
  bounded_root_set : prop_implication_f_extended_scheme_cofinal_bounds
  valuation_sum_cond : nonzero_valuation_sum_identity_conditional
  rank_bound_valuation_approx : submodule_rank_bound_conditional_valuation_residue_field_approximation_3
  approx_cond : approximation_submodule_existence_conditional_valuation_residue_field_approximation_2
  valuation_surj : valuation_bound_surjectivity_implication
  special_pair_conditional : special_pair_structure_conditional
  scaling_element_conditional : scaling_element_existence_conditional
  height_implication_2 : implication_integral_to_extended_scheme_height_properties_4
  base_implies_germ_2 : base_implies_germ
  lin_dep_impl : linear_dependence_implication
  germ_decomposition : germ_decomposition_implication
  valuation_residue_approx : valuation_bound_implication_valuation_residue_field_approximation
  product_valuation_implication : product_valuation_implication_valuation_residue_field_approximation_2
  h_inv_val_impl : inverse_valuation_implication
  valuation_root_bound : valuation_root_bound_implication
  trivial_pred_implication : splitting_field_implication
  val_frame_hyp : valuation_frame_solution_existence_hypotheses
  finite_set_approx_alias : finite_set_approximation_property_alias
  off_diagonal_valuation_hyp : off_diagonal_sum_valuation_bound_hypotheses
  off_diag_nonvanish : off_diagonal_nonvanishing_hypotheses
  off_diag_valuation_hypotheses : off_diagonal_valuation_membership_hypotheses
  off_diag_transfer_2 : off_diagonal_valuation_transfer_hypotheses
  h_approximation_6 : main_theorem_hypotheses_valuation_residue_field_approximation_2
  lift_preservation_4 : lift_preserves_property_d_prop
  unique_root_conditional : unique_root_existence_conditional
  kappa_conditional : kappa_formula_conditional
  formula_conditional : up_minus_formula_conditional
  term_kvdjrh : up_minus_bounds_conditional
  finset_sum_bound_2 : finset_sum_bound_conditional
  degree_cardinality_conditional : degree_cardinality_inequality_conditional
  h_reverse_degree : hypotheses_for_reverse_degree_cardinality
  refined_existence_hypotheses : hypotheses_for_refined_structure_existence
  factorization_statement : factorization_property_S_statement
  galois_finset_stmt : galois_stable_finset_statement
  extended_scheme_cofinal_bounds_2 : main_implication_8_extended_scheme_cofinal_bounds
  offdiag_equivalence : valuation_offdiag_equivalence_statement
  valuation_bound_9 : non_algebraic_valuation_bound_statement
  galois_fixed_pt_approx : galois_fixed_point_statement_valuation_residue_field_approximation_2
  galois_contraction : galois_action_contraction_statement
  h_main_valuation_hypotheses : hypotheses_for_main_valuation_theorem

theorem frame_factorization_main_statement_holds : frame_factorization_main_statement := by
  intro hA hE hN L Ω F _ _ _ _ _ b hb _ X B hB hr
  obtain ⟨S, V, f, hV, hT, hw⟩ := hE L Ω F b hb X B hB hr
  obtain ⟨S', V', hV', hn, hrange, ht⟩ := hN L Ω F b S V hb hV X B f hT
  obtain ⟨sp, par, hM⟩ := hA L Ω F b S' V' hb hV' f X hn fun β hβ => (ht β hβ).elim fun a h => ⟨_, h⟩
  refine ⟨S', ⟨V', sp, par⟩, hM, fun w => ?_, fun β hβ => (ht β hβ).elim fun a h => ⟨a, h.2⟩⟩
  rw [← hw w]
  exact Set.ext_iff.1 hrange w

theorem core_conjunction (s : valuation_subring_axioms) (hC : conjecture_bundle_reduced_basis_valuation) (hA : combined_axioms_bundle) : combined_coverage_property ∧ def_derivation_height_main_2 ∧ valuation_approximation_main_reduced_basis_valuation := by
  have h_step_4 := s.val_ext_alias
  have s_4 := s.transcendental_valuation_characterization_alias_2
  have s_applied_to_witness := s.ext_implies_approx h_step_4
  have h_s_apply_4 := s.extension_implies_transc h_step_4
  have h_sheaf_data := s.valuation_ext
  have h_3 := s.valuation_comp_alias
  have h_apply_chain := s.chain_implies_conclusion h_step_4 s_applied_to_witness h_3
  have h_intro_73 := s.approx_from_main h_step_4
  have h_applied_21 := s.extension_from_approximation_2 h_sheaf_data h_3 h_intro_73
  have h_result_29 := s.transcendental_from_extension_2 h_s_apply_4 h_sheaf_data h_apply_chain h_applied_21
  have h_apply_result := s.lift_implies_base_prop_2 hC h_step_4 s_4 s_applied_to_witness
  have s_apply_8 := s.sep_approx_chain h_intro_73
  have h_applied := s.galois_extension s_apply_8
  have h_applied_result_5 := s.field_main_implication hA h_sheaf_data h_3 h_applied_21 h_applied
  have apply_s_map := s.valuation_ring_implication_6 h_apply_chain h_applied_result_5
  have h_applied_8 := s.valuation_residue_approx_5 hA h_step_4 s_applied_to_witness apply_s_map
  have s_apply_9 := s.valuation_ring_implication_2 s_applied_to_witness apply_s_map h_apply_chain
  have h_apply_result_3 := s.valuation_residue_approx_2 s_applied_to_witness s_apply_9 h_apply_chain
  have h_applied_lemma := s.val_ring_imp_e h_step_4 s_applied_to_witness
  have h_theta_transform := s.local_implication_double_c_2 s_applied_to_witness h_apply_chain h_intro_73 h_result_29 apply_s_map h_apply_result_3 h_applied_lemma
  have h_aeval_nonvanish := s.height_house_bound hC s_4 h_theta_transform
  have h_bound_result := s.valuation_ring_implication_5 hC s_4 s_applied_to_witness h_apply_chain h_intro_73 h_result_29 h_applied_8 h_aeval_nonvanish
  have h_apply_9 := s.norm_implies_integral hA
  have apply_main_estimate := s.bounded_module hC h_step_4 s_4 h_apply_chain
  have h_smooth_integral := s.finite_module_from_hypotheses_2 hA h_bound_result apply_main_estimate
  have h_s_apply_2 := s.h_integral_element_2 hC h_step_4 s_4 s_applied_to_witness s_apply_9
  have h_result_36 := s.val_ext_from_hyp hC h_step_4 apply_main_estimate h_s_apply_2
  have h_main_claim_4 := s.tensor_smooth_lifting hC h_step_4 s_4 apply_main_estimate h_result_36
  have h_field_membership_2 := s.norm_product_formula_alias_valuation_residue_field_approximation
  have s_applied_14 := s.norm_product_transcendental h_field_membership_2
  have aux_apply_x := s.chain_four hC h_step_4 s_4 s_applied_to_witness h_intro_73 apply_s_map apply_main_estimate
  have h_apply_4 := s.norm_factorization_implication h_step_4 s_applied_to_witness apply_main_estimate s_applied_14 aux_apply_x
  have sieve_construction_2 := s.root_mult_implies hC
  have h_applied_28 := s.valuation_root_impl h_step_4
  have h_apply_24 := s.lattice_implies_separating hC h_step_4 s_4 apply_main_estimate h_apply_4 sieve_construction_2 h_applied_28
  have degree_bound_2 := s.degree_additivity_implication_2 hC s_4 apply_main_estimate h_apply_24
  have h_apply_33 := s.degree_bounds_partials h_main_claim_4
  have h_intro_2 := s.ring_hom_ext_prop hC h_step_4 s_applied_to_witness apply_main_estimate h_main_claim_4 h_apply_24 h_applied_28
  have h_decomp_8 := s.approximation_classification hC s_4 h_main_claim_4 h_intro_2
  have s_applied_6 := s.partial_fraction_chain hC s_4 apply_main_estimate h_main_claim_4
  have h_intro_var_4 := s.perturbation_chain hC s_4 apply_main_estimate h_main_claim_4
  have apply_main_result := s.bounded_root_set hC apply_main_estimate h_main_claim_4 h_apply_24 h_apply_33 h_decomp_8 h_intro_var_4
  have w_subscheme_lift := s.valuation_sum_cond hC h_step_4 s_applied_to_witness h_intro_73 apply_main_estimate h_main_claim_4 apply_main_result
  have s_result := s.rank_bound_valuation_approx apply_main_estimate
  have h_apply_26 := s.approx_cond hC
  have h_step_result_4 := s.valuation_surj hC s_4 h_applied_8 apply_main_estimate h_main_claim_4 degree_bound_2 s_result h_apply_26
  have h_apply_result_4 := s.special_pair_conditional hC apply_main_estimate h_main_claim_4 h_step_result_4
  have h_s_apply_9 := s.scaling_element_conditional hC apply_main_estimate h_main_claim_4 h_apply_result_4
  have h_applied_result := s.height_implication_2 hC apply_main_estimate h_main_claim_4 h_s_apply_9
  have apply_main_lemma := s.base_implies_germ_2 hC apply_main_estimate h_main_claim_4 w_subscheme_lift h_apply_result_4 h_s_apply_9 h_applied_result
  have h_apply_10 := s.lin_dep_impl hC
  have s_result_3 := s.germ_decomposition hC apply_main_estimate h_apply_10
  have s_apply_6 := s.valuation_residue_approx hC apply_main_estimate
  have h_scale_apply := s.product_valuation_implication hC apply_main_estimate s_result_3 s_apply_6
  have term_gyhjeo := s.h_inv_val_impl s_applied_6
  have s_applied := s.valuation_root_bound s_4 h_main_claim_4 h_decomp_8 h_applied_result
  have h_analytic_solution := s.trivial_pred_implication hC h_main_claim_4 h_decomp_8 s_applied_6 h_apply_result_4 apply_main_lemma term_gyhjeo s_applied
  have h_s_application_2 := s.val_frame_hyp hC s_4 h_theta_transform apply_main_estimate h_smooth_integral h_apply_result_4 h_scale_apply h_analytic_solution
  have h_s_property := s.finite_set_approx_alias
  have h_aux_result_5 := s.off_diagonal_valuation_hyp h_step_4 s_4 s_applied_to_witness
  have h_applied_4 := s.off_diag_nonvanish s_4
  have h_applied_24 := s.off_diag_valuation_hypotheses hC
  have h_s_witness := s.off_diag_transfer_2 hC apply_main_estimate
  have s_main_conclusion := s.h_approximation_6 hC s_4 s_applied_to_witness h_result_29 h_apply_result apply_main_estimate h_s_property h_aux_result_5
    h_applied_4 h_applied_24 h_s_witness
  have transfer_result := s.lift_preservation_4 hC apply_main_estimate h_main_claim_4
  have s_result_4 := s.unique_root_conditional hC s_4 apply_main_estimate h_main_claim_4 transfer_result
  have h_s_bound_2 := s.kappa_conditional hC
  have smoothness_fact := s.formula_conditional hC apply_main_estimate h_main_claim_4 w_subscheme_lift h_s_bound_2
  have h_result_20 := s.term_kvdjrh hC apply_main_estimate h_main_claim_4 w_subscheme_lift s_result_4 h_s_bound_2 smoothness_fact
  have h_result := s.finset_sum_bound_2 hC h_main_claim_4 h_decomp_8 h_s_bound_2
  have h_applied_29 := s.degree_cardinality_conditional h_main_claim_4 h_step_result_4
  have h_applied_5 := s.h_reverse_degree h_main_claim_4 h_result_20 h_result h_applied_29
  have s_apply_5 := s.refined_existence_hypotheses h_main_claim_4 h_applied_5
  have h_frame_factorization := frame_factorization_main_statement_holds h_s_application_2 s_main_conclusion s_apply_5
  have h_s_apply_7 := s.factorization_statement hC apply_main_estimate
  have s_apply_7 := s.galois_finset_stmt hC h_s_bound_2
  have h_intro_var_13 := s.extended_scheme_cofinal_bounds_2
  have s_apply_ha := s.offdiag_equivalence hA s_4 h_apply_9
  have h_conclusion_2 := s.valuation_bound_9 hC hA h_step_4 s_applied_to_witness h_apply_9
  have h_bound_21 := s.galois_fixed_pt_approx hA h_apply_9
  have h_result_28 := s.galois_contraction hC hA h_step_4 s_applied_to_witness h_result_29 s_apply_9 h_apply_9 h_s_bound_2 h_conclusion_2
    h_bound_21
  have satisfies_conditions := s.h_main_valuation_hypotheses hA h_apply_9 h_frame_factorization h_s_apply_7 s_apply_7 s_apply_ha h_result_28
  refine ⟨fun L Ω F _ _ _ _ _ _ t ht _ C => ⟨fun b => ?_, satisfies_conditions L Ω F t ht C⟩,
    fun L Ω F _ _ _ _ _ _ t ht _ X b S M hM => h_s_apply_7 L Ω F b.1 (h_apply_9 L Ω t ht b) X S M hM,
    fun L Ω F _ _ _ _ _ _ t ht b w z hw => ?_⟩
  · obtain ⟨B, hB, hr, hγ⟩ := s_apply_7 L Ω F t ht C
    obtain ⟨S, M, hM, hw, -⟩ := h_frame_factorization L Ω F b.1 (h_apply_9 L Ω t ht b) C.X B hB hr
    exact ⟨S, M, hM, h_intro_var_13 L Ω F t ht C b B S M hγ hw⟩
  · have hb := h_apply_9 L Ω t ht b
    have hfin := (hC.derivation_negativity_degree Ω F z ((s_4 L Ω F b.1 hb w z).2 hw).2.2.1).1
    refine ⟨((h_apply_chain L Ω F b.1 hb w z hw).2.2 inferInstance).2, fun a => h_theta_transform L Ω F b.1 hb w z a hw hfin,
      h_bound_result L Ω F b.1 hb w z hw, ?_⟩
    obtain ⟨S, V, e, hV, he⟩ := h_apply_result L Ω F b.1 hb Unit (fun _ => w) (fun _ => z)
      (fun _ _ _ => rfl) fun _ => hw
    exact ⟨S, V, hV, he⟩

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
