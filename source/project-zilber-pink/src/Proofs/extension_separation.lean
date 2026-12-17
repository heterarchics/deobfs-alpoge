import Proofs.automorphic_transfer_hypotheses_3
import Proofs.automorphic_transfer_hypotheses
import Proofs.axiom_bundle_derivations_2
import Proofs.axiom_bundle_transcendence
import Proofs.period_domain_axioms
import Proofs.galois_scalar_factorization
import Proofs.poly_vanishing_composite
import Proofs.homogeneous_vanishing_lattice
import Proofs.homogeneous_poly_inequalities
import Proofs.analytic_matrix_ops
import Proofs.trace_pairing_positivity
import Proofs.commutator_complex_structure

set_option autoImplicit false
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
theorem extension_properties (r : branch_cover_hypotheses_bundle) (e : Ext) : reduced_equiv_property ∧ finite_cover_existence_good_uniformization_hypotheses ∧ uniqueness_claim :=
  have diff_implies_analytic : differentiable_implies_analytic_good_uniformization_hypotheses := r.diff_implies_analytic
  have prime_ideal_locus : prime_ideal_zero_locus_existence := r.prime_ideal_locus
  have subalgebra_from_hypotheses_2 : reduced_equiv_property := r.subalgebra_from_hypotheses_2 e.modular_estimates_2 e.sl2_module
  have nonzero_set_preconnected_2 : nonzero_set_preconnected := r.nonzero_set_preconnected_2
  have conjunction_of_hyp : injective_fderiv_and_chart_existence := r.conjunction_of_hyp e.hL2 e.symplectic_embedding_axioms_2 e.orbit_decomposition_axioms_2 e.complex_conjugation_axioms_2 e.orbit_stabilizer_axioms_2 e.cocycle_x e.ps_val_galois e.orbit_separation nonzero_set_preconnected_2 prime_ideal_locus subalgebra_from_hypotheses_2
  have lift_decomp_prop : lift_decomposition_property := r.lift_decomp_prop
  have branch_cover_hyp : finite_basis_property := r.branch_cover_hyp e.cocycle_x e.analytic_lift
  have main_implication_denominator : cross_domain_galois_bound := r.main_implication_denominator e.nonvanishing_set_connected
  have main_implication_invariance_2 : invariant_function_dependence := r.main_implication_invariance_2 e.cocycle_x e.nonvanishing_set_connected branch_cover_hyp main_implication_denominator
  have subalg_membership_hyp : analytic_function_subalgebra_membership := r.subalg_membership_hyp e.alg_indep_sym_matrix e.symmetric_matrix_foundation_4 e.analytic_inverse_symmetric e.spectrum_map_comp_2 e.spectrum_map_composition e.zmod_two_2 e.ext_3 lift_decomp_prop main_implication_invariance_2
  have analytic_ext_prop : analytic_extension_property_good_uniformization_hypotheses := r.analytic_ext_prop
  have periodic_point_hyp : preconnected_periodic_point := r.periodic_point_hyp e.zariski_dense_ext e.analytic_inverse_symmetric e.zmod_two_2
  have h_lattice_bound_3 : main_conjecture_unfolded := main_result_55 e.ps_val_galois e.valuation_bound_submodule_2 diff_implies_analytic prime_ideal_locus subalgebra_from_hypotheses_2 conjunction_of_hyp subalg_membership_hyp analytic_ext_prop periodic_point_hyp
  have period_map_main_implication_2 : period_map_analyticity := r.period_map_main_implication_2 e.extension_defect e.threshold_bound_indexing_construction
  have period_map_consequence : germ_existence_statement := r.period_map_consequence e.modular_estimates_2 e.lattice_domain_bound e.complex_conjugation_axioms_2 period_map_main_implication_2
  have growth_bound : norm_polynomial_growth_bound := r.growth_bound e.diff_order_3 e.hJ2 e.cocycle_x
  have matrix_bound : matrix_entry_growth_bound := r.matrix_bound e.hJ1 e.hJ2 e.modular_estimates_2 e.analytic_image_bound_2
  have exponential_bound : exponential_growth_bound_good_uniformization_hypotheses := r.exponential_bound e.orbit_decomposition_axioms_2 matrix_bound
  have inverse_subalgebra : inverse_coefficient_subalgebra := r.inverse_subalgebra e.sl2_module nonzero_set_preconnected_2 subalgebra_from_hypotheses_2 growth_bound exponential_bound subalg_membership_hyp
  have det_property : derivation_action_on_special_element := r.det_property e.relation_degree_field e.analyticity_derivative e.commutator_relation e.commutator_relation_2
  have main_hypothesis_2 : equivariant_determinant_ratio_property := r.main_hypothesis_2 e.hL2 e.symplectic_embedding_axioms_2 e.orbit_decomposition_axioms_2 e.cocycle_x e.fderiv_denom_id_2 e.sl2_module e.ps_val_galois subalgebra_from_hypotheses_2 det_property
  have h_invariant_exists : invariant_function_existence := invariant_existence_hypotheses_instance e.cocycle_x e.fderiv_denom_id_2 e.valuation_bound_submodule_2
  have chart_reduction : local_chart_reduction := r.chart_reduction e.valuation_bound_submodule_2 analytic_ext_prop
  have h_finite_cover_2 : finite_cover_existence_good_uniformization_hypotheses := main_result_good_uniformization_hypotheses e.base_data_prop e.sl2_module e.ps_val_galois e.rational_point_growth subalgebra_from_hypotheses_2 conjunction_of_hyp inverse_subalgebra det_property main_hypothesis_2 h_invariant_exists chart_reduction periodic_point_hyp
  have equivariant_under_iso : equivariant_under_linear_iso := r.equivariant_under_iso
  have special_repr_impl : existence_of_special_representations := r.special_repr_impl e.extension_defect e.hJ1 e.modular_estimates_2 e.conjecture_main_3
  have hHT : number_theoretic_transfer := r.hHT e.modular_estimates_2
  have h_main_implication_10 : submodule_span_condition_good_uniformization_hypotheses := r.h_main_implication_10 special_repr_impl hHT e.residue_ring_hom
  have main_implication_12 : rational_and_real_valuation_conditions := r.main_implication_12 e.ext_2 special_repr_impl hHT e.uniform_nonvanishing_bound h_main_implication_10
  have implication_chain_13 : ideal_membership_and_gamma_invariance := r.implication_chain_13 e.hJ1 e.modular_estimates_2 e.nilpotency_transfer e.coeff_map_3 e.lie_subalgebra_chain
  have trace_ineq_bound : trace_inequality_bound_good_uniformization_hypotheses := r.trace_ineq_bound
  have main_theorem_chain_2 : existence_of_special_element_good_uniformization_hypotheses := r.main_theorem_chain_2 e.hL2 e.symplectic_embedding_axioms_2 e.orbit_decomposition_axioms_2 e.cocycle_x matrix_bound period_map_main_implication_2 trace_ineq_bound
  have decomp_implication_2 : existence_axiom := r.decomp_implication_2 special_repr_impl hHT
  have analytic_const_impl : combined_property_def := r.analytic_const_impl e.lattice_domain_bound
  have main_implication_13 : separable_element := r.main_implication_13 e.extension_defect e.threshold_bound_indexing_construction e.modular_estimates_2 e.local_diffeomorphism_2 e.residue_ring_hom analytic_const_impl
  have main_implication_10 : connected_periodicity_implies_pi_condition := r.main_implication_10 hHT decomp_implication_2 main_implication_13
  have rational_submodule_ext : pair_to_lie_eval := r.rational_submodule_ext
  have coboundary_exists : coboundary_representative_existence := r.coboundary_exists
  have main_implication_7 : coboundary_shift_existence := r.main_implication_7 e.hJ1 matrix_bound
  have constancy_hyp : invariant_function_constancy_good_uniformization_hypotheses := r.constancy_hyp e.monotone_growth_cond e.lattice_domain_bound e.hK2 branch_cover_hyp
  have subharmonic_implication : sqrt_trace_subharmonic := r.subharmonic_implication e.extension_defect
  have main_implication_6 : equivariant_projection_existence := r.main_implication_6 special_repr_impl hHT main_implication_13
  have h_main_implication_8 : fixed_point_in_stable_submodule := r.h_main_implication_8 e.extension_defect e.hJ1 e.modular_estimates_2 e.conjecture_main_3 constancy_hyp subharmonic_implication analytic_const_impl main_implication_6
  have h_param_scheme : complex_torus_lattice := r.h_param_scheme
  have hD0 : zero_pos_def := r.hD0 h_param_scheme main_implication_10 coboundary_exists main_implication_7 h_main_implication_8
  have diff_span_inv_hyp : difference_span_invariance := r.diff_span_inv_hyp analytic_const_impl main_implication_12
  have implies_sum_bounds : ax_schining_main := r.implies_sum_bounds main_implication_10 rational_submodule_ext coboundary_exists main_implication_7 h_main_implication_8 hD0 diff_span_inv_hyp
  have negligible_implication : imaginary_linear_growth_implies_negligible_real := r.negligible_implication e.analytic_image_bound_2
  have stabilizer_bound : stabilizer_quadratic_bound := r.stabilizer_bound e.hJ1 main_implication_12 main_implication_6
  have bilinear_vanishing_hyp : bilinear_form_vanishing := r.bilinear_vanishing_hyp e.extension_defect e.hJ1 e.modular_estimates_2 matrix_bound constancy_hyp negligible_implication analytic_const_impl main_implication_12 stabilizer_bound
  have inv_decomp_hypotheses : matrix_determinant_diophantine_approximation := r.inv_decomp_hypotheses main_implication_10 main_implication_12 rational_submodule_ext main_implication_7 bilinear_vanishing_hyp
  have repr_implies_invariance : submodule_shift_invariance_good_uniformization_hypotheses := r.repr_implies_invariance h_param_scheme
  have cocycle_vanishing_2 : cocycle_vanishing := r.cocycle_vanishing_2 h_param_scheme repr_implies_invariance
  have commutator_decomp_hyp : hypothesis_pairwise := r.commutator_decomp_hyp e.seminorm_axioms_2 e.symplectic_embedding_axioms_2 h_param_scheme cocycle_vanishing_2
  have h_good_structure : existence_of_good_structure := main_result_chain_two e.hL2 e.axiom_equivariance_3 e.seminorm_axioms_2 e.symplectic_embedding_axioms_2 e.orbit_decomposition_axioms_2 e.complex_conjugation_axioms_2 e.h_symplectic_axioms e.stabilizer_axioms_2 e.cocycle_x e.main_existence e.lie_subalgebra_chain main_implication_12 implication_chain_13 main_theorem_chain_2 implies_sum_bounds inv_decomp_hypotheses commutator_decomp_hyp
  have h_parametric_algebraicity : unique_fixed_point_nearby := r.h_parametric_algebraicity e.hL2 e.galois_gl_finite_fiber_4 e.axiom_equivariance_3 e.galois_ring_of_int e.symplectic_embedding_axioms_2 e.orbit_decomposition_axioms_2
  have analytic_lift_chain : multivariable_analytic_lift_property := r.analytic_lift_chain e.extension_defect e.valuation_bound_submodule_2 e.lattice_domain_bound main_implication_invariance_2
  have lie_scalar_nonzero_chain : subgroup_action_scalar_nonzero := r.lie_scalar_nonzero_chain e.pade_approx_main e.gram_det e.symplectic_embedding_axioms_2
  have lie_membership_chain : span_range_lie_membership := r.lie_membership_chain e.extension_defect e.threshold_bound_indexing_construction e.seminorm_axioms_2
  have fixed_point_implication_2 : step_2_commutator_property := r.fixed_point_implication_2 e.complexification_tensor_lift_2 e.gram_det
  have central_elem_decomp : central_element_decomposition := r.central_elem_decomp e.pade_approx_main e.gram_det
  have eval_agreement : evaluation_agreement_submodule := r.eval_agreement e.seminorm_axioms_2 e.complex_conjugation_axioms_2 e.stabilizer_axioms_2 fixed_point_implication_2 central_elem_decomp
  have symplectic_action_chain : goal_g := r.symplectic_action_chain e.seminorm_axioms_2 e.symplectic_embedding_axioms_2 e.complex_conjugation_axioms_2 e.h_symplectic_axioms eval_agreement
  have main_conclusion_5 : uniqueness_claim := hypothesis_chain_yields_main_conclusion e.extension_defect e.spectrum_map_comp_2 e.connected_component_subgroup_2 e.etale_lifting_3 e.analytic_approx equivariant_under_iso lift_decomp_prop h_good_structure h_parametric_algebraicity analytic_lift_chain lie_scalar_nonzero_chain lie_membership_chain symplectic_action_chain
  ⟨subalgebra_from_hypotheses_2, h_finite_cover_2, main_conclusion_5⟩
end theta_series_lie_algebra.good_uniformization_hypotheses
namespace automorphic_transfer_framework.extension_separation_properties
open almost_complex_lattice_automorphic
theorem and_for_large_k : theta_series_lie_algebra.good_uniformization_hypotheses.reduced_equiv_property ∧ theta_series_lie_algebra.good_uniformization_hypotheses.finite_cover_existence_good_uniformization_hypotheses ∧ theta_series_lie_algebra.good_uniformization_hypotheses.uniqueness_claim := theta_series_lie_algebra.good_uniformization_hypotheses.extension_properties (period_domain_axioms.nested_sigma_type_property_for_order_element ⟨⟩) (period_domain_axioms.ext_property_holds ⟨⟩)
theorem special_mu_set : automorphic_forms_lie_algebra.hodge_locus_property := automorphic_forms_lie_algebra.trace_pairing_positivity.cartan_element_in_center (period_domain_axioms.axiom_bundle_derives_period_domain_axiom ⟨⟩) (period_domain_axioms.prop_6_2 ⟨⟩) (period_domain_axioms.prop_11_axiom_bundle_derivations ⟨⟩) (period_domain_axioms.prop_13_axiom_bundle_derivations ⟨⟩) (period_domain_axioms.lie_algebra_chart_existence_holds ⟨⟩)
theorem surj_onto_image : automorphic_forms_lie_algebra.local_trivialization_exists := automorphic_forms_lie_algebra.commutator_triple_identities.surj_onto_image (period_domain_axioms.axiom_bundle_derives_period_domain_axiom ⟨⟩) (period_domain_axioms.prop_6_2 ⟨⟩)
theorem zero_is_symplectic : transfer_structure_congruence.valid_pair_exists_for_all_g := transfer_structure_congruence.def_family_of_subgroups.zero_is_symplectic (period_domain_axioms.axiom_bundle_derives_period_domain_axiom ⟨⟩) (period_domain_axioms.prop_6_2 ⟨⟩) special_mu_set surj_onto_image
theorem map_preserves_matrix : transfer_structure_congruence.nilpotent_exp_approximation := transfer_structure_congruence.def_family_of_subgroups.map_preserves_matrix (period_domain_axioms.axiom_bundle_derives_period_domain_axiom ⟨⟩) (period_domain_axioms.derive_symplectic_action_axiom ⟨⟩)
theorem field_automorphism_transfer_instance : transfer_structure_congruence.field_automorphism_transfer := transfer_structure_congruence.def_family_of_subgroups.field_automorphism_transfer_instance
  (period_domain_axioms.axiom_bundle_derives_period_domain_axiom ⟨⟩) (period_domain_axioms.derive_symplectic_action_axiom ⟨⟩) (period_domain_axioms.inverse_approximation_compatibility_holds ⟨⟩) (period_domain_axioms.analytic_closure_implies_automorphism_transitivity ⟨⟩) (period_domain_axioms.prop_25 ⟨⟩) (axiom_bundle_implications.implies_axiom_bundle_field_properties_4 ⟨⟩)
theorem swap_flag : transfer_structure_congruence.separation_implies_matrix_representation := transfer_structure_congruence.def_family_of_subgroups.opaque_main_result_with_many_hypotheses_antisymmetric_forms_and_lie_algebra_coordinates
  (period_domain_axioms.axiom_bundle_derives_forall_g_exists_base ⟨⟩) (period_domain_axioms.analytic_closure_implies_arithmetic_group_properties ⟨⟩) (period_domain_axioms.prop_holds_axiom_bundle_derivations_5 ⟨⟩) (period_domain_axioms.compact_nonvanishing_control_from_axioms ⟨⟩) (period_domain_axioms.prop_37 ⟨⟩) (period_domain_axioms.inverse_approximation_compatibility_holds ⟨⟩)
  (period_domain_axioms.prop_25 ⟨⟩) (period_domain_axioms.derive_sym_action_and_group_cocycle ⟨⟩) (period_domain_axioms.rational_point_modular_growth_from_axioms ⟨⟩) (automorphic_forms_lie_algebra.complex_structure_analytic_matrices.lifted_char_poly_eval special_mu_set surj_onto_image) (axiom_bundle_implications.subobject_property_three_instance ⟨⟩)
  (axiom_bundle_implications.implies_axiom_bundle_field_properties_4 ⟨⟩)
theorem main_result_lp : transfer_structure_congruence.separation_product_closure := transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.main_result_lp (axiom_bundle_implications.direct_sum_preserves_structure_property ⟨⟩)
theorem zero_w_in_G_zero : transfer_structure_congruence.separation_property_transfer_structure_congruence := transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.zero_w_in_G_zero
  (axiom_bundle_implications.analytic_zariski_dense_extension_from_axioms ⟨⟩) (axiom_bundle_implications.implies_axiom_bundle_field_properties_5 ⟨⟩) (axiom_bundle_implications.lie_structure_domain_consistency ⟨⟩) (axiom_bundle_implications.implies_axiom_bundle_field_properties_4 ⟨⟩) (axiom_bundle_implications.field_structure_lie_algebra_invariant_property ⟨⟩)
  (axiom_bundle_implications.field_structure_slice_set_lattice_property ⟨⟩) (axiom_bundle_implications.subobject_property_three_instance ⟨⟩) (axiom_bundle_implications.subobject_property_four_instance ⟨⟩) (axiom_bundle_implications.automorphic_function_algebra_from_structure ⟨⟩) (axiom_bundle_implications.function_space_separation_from ⟨⟩)
  (axiom_bundle_implications.def_base_existence_from_structure ⟨⟩) (axiom_bundle_implications.prop_b6_from_object ⟨⟩) (axiom_bundle_implications.prop_b_monic_polynomial_annihilation ⟨⟩)
theorem embed_to_r_vector : transfer_structure_congruence.integer_matrix_properties := transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.embed_to_r_vector
  (axiom_bundle_implications.implies_axiom_bundle_field_properties_4 ⟨⟩) (axiom_bundle_implications.subfield_pair_construction_from_descent_holds ⟨⟩) (axiom_bundle_implications.direct_sum_decomposition_existence ⟨⟩) (axiom_bundle_implications.direct_sum_preserves_structure_property ⟨⟩) (axiom_bundle_implications.direct_sum_preserves_tensors_property ⟨⟩)
  (axiom_bundle_implications.fraction_ring_abbrev_from_structure ⟨⟩) zero_w_in_G_zero main_result_lp swap_flag
theorem ext_structure_implies_property : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.bounded_degree_universal_property := period_domain_axioms.prop_b1_of ⟨⟩
section
open almost_complex_lattice_automorphic.Z
theorem analytic_function_constant_on_lifts : Z.induction_scheme_ultraproduct_convergence := geometric_nullstellensatz_condition.main_result_section (axiom_bundle_implications.schanuel_type_inequality_from_structure ⟨⟩) theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K.subfield_containment_small_bounded (axiom_bundle_implications.main_height_axiom_from_structure ⟨⟩) (axiom_bundle_implications.vanishing_ideal_properties_from_axioms ⟨⟩) A.main_result A.rational_function_representation_main A.transfer_integral_dependence_bounded_ratio A.gcd_in_span_bound
theorem p_adic_main_theorem : Z.torus_fourier_theta_series := OpSubgroupStructure.p_adic_main_theorem (axiom_bundle_implications.eigenvalue_compatibility_under_morphism_holds ⟨⟩) (axiom_bundle_implications.expressible_by_small_circuit_property ⟨⟩)
theorem tag_of : Z.subring_containment_property := OpSubgroupStructure.tag_of (axiom_bundle_implications.component_filtration_decomposition_holds ⟨⟩) (axiom_bundle_implications.substructure_chart_polynomial_property_holds ⟨⟩) (axiom_bundle_implications.countable_subfield_galois_property_axiom_bundle_derivations ⟨⟩) A.galois_invariant_ideal_membership_valuation_integrality_and_nullstellensatz p_adic_main_theorem
theorem fderiv_re_eq_mul_re : Z.odd_prime_quadratic_form_condition := OpSubgroupStructure.fderiv_re_eq_mul_re (axiom_bundle_implications.component_filtration_decomposition_holds ⟨⟩) (axiom_bundle_implications.substructure_chart_polynomial_property_holds ⟨⟩) A.den A.evaluation_norm_bound
theorem pair_compat : Z.existence_of_interpolation_data :=
  have cn := axiom_bundle_implications.component_filtration_decomposition_holds ⟨⟩
  have matrix_entry_bound_conjTranspose := axiom_bundle_implications.substructure_chart_polynomial_property_holds ⟨⟩
  have block_embed := axiom_bundle_implications.local_analytic_continuation_from_structure_axiom_bundle_field_properties ⟨⟩
  have product_height := axiom_bundle_implications.analytic_function_algebra_closure_axiom_bundle_field_properties ⟨⟩
  transcendental_witness.interpolation_data_existence_analytic_sections_and_group_actions weight_diagonal_matrix.determinant_power_analytic_identity_instance weight_diagonal_matrix.lie_algebra_result A.main_result matrix_entry_bound_conjTranspose product_height cn (axiom_bundle_implications.algebra_closure_property_from_structure ⟨⟩) L.field_property_instance (axiom_bundle_implications.differentiable_implies_analytic_holds ⟨⟩) (ultraproduct_germs_and_hyperfilter.summand_weight cn matrix_entry_bound_conjTranspose) ultraproduct_germs_and_hyperfilter.analytic_det_one_holds
    (weight_diagonal_matrix.swap_limit cn ultraproduct_germs_and_hyperfilter.mid ultraproduct_germs_and_hyperfilter.analytic_det_one_holds) (covering_condition_weight_decomposition_proximity.opaque_theorem_norm_estimates_and_exponential_decay (holds_free_lattice_evaluation.exponential_decay_bound_unconditional cn matrix_entry_bound_conjTranspose block_embed) cn) (weight_diagonal_matrix.cons_vector_def (holds_free_lattice_evaluation.exp_lower_bound_H cn matrix_entry_bound_conjTranspose block_embed (axiom_bundle_implications.finite_covering_exists_from_structure ⟨⟩))
      (covering_condition_weight_decomposition_proximity.main_result_wrapper (holds_free_lattice_evaluation.low cn matrix_entry_bound_conjTranspose block_embed) (holds_free_lattice_evaluation.exponential_decay_bound_unconditional cn matrix_entry_bound_conjTranspose block_embed) ultraproduct_germs_and_hyperfilter.analytic_det_one_holds (axiom_bundle_implications.valuation_construction_via_power_map_axiom_bundle_field_properties ⟨⟩) product_height cn)) (OpSubgroupStructure.complement_mul_mu product_height (axiom_bundle_implications.lie_algebra_local_bound_prop2 ⟨⟩))
    (analytic_dependence_and_polynomial_lifts.main_result_placeholder_analytic_dependence_and_polynomial_lifts (axiom_bundle_implications.transcendence_degree_bound_from_axioms ⟨⟩) L.arc_relation_property_instance L.eventual_algebraicity_holds (axiom_bundle_implications.group_g_property_9 ⟨⟩) (axiom_bundle_implications.group_g_property_10 ⟨⟩) (axiom_bundle_implications.lie_algebra_local_bound_from_structure ⟨⟩)) OpSubgroupStructure.eventual_multiplication_by_coordinates_transfer tag_of
end
theorem cast_to_complex (S : zeta_measure_structure) (e : bounded_N_property S) : trivial_spectrum S := axiom_bundle_implications.theorem_field_axiom_consequences_7 ⟨⟩ S e (axiom_bundle_implications.all_satisfying_implies_property_from_structure ⟨⟩ S e) (axiom_bundle_implications.theorem_field_axiom_consequences_5 ⟨⟩ S)
theorem existence_of_commuting_projection : group_action_analytic_chart_data.algebraic_structure_statement := axiom_bundle_implications.valuation_bound_on_hom_subgroup ⟨⟩
theorem schmidt_subspace_bound_via_theorem_a : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.schmidt_subspace_bound_height_bounds_and_theta_series_approximation := period_domain_axioms.schmidt_subspace_bound_from_structure ⟨⟩
theorem local_data_update : matrix_quadratic_form_bounds.analytic_zariski_dense_extension := axiom_bundle_implications.analytic_zariski_dense_extension_from_axioms ⟨⟩
theorem eval_shift_hom (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) : H.commutativity_under_transfer (S.C D) := axiom_bundle_implications.main_hypothesis_property_a4 ⟨⟩ (axiom_bundle_implications.field_structure_lie_algebra_invariant_property ⟨⟩) (axiom_bundle_implications.structure_property_1 ⟨⟩) (axiom_bundle_implications.ring_homomorphism_properties_from_structure_axiom_bundle_field_properties ⟨⟩) S D
end automorphic_transfer_framework.extension_separation_properties
namespace automorphic_transfer_framework
open extension_separation_properties
theorem main_hypotheses_bundle_implies_opaque_prop : main_hypotheses_bundle_automorphic_transfer_framework_3 := ⟨
  (period_domain_axioms.composite_prop_bundle_1_holds ⟨⟩), (period_domain_axioms.span_of_characteristic_functions_holds_for_structured_element ⟨⟩), (period_domain_axioms.composite_bundle_three_from_struct ⟨⟩), (period_domain_axioms.composite_bundle_4_from_struct ⟨⟩), (period_domain_axioms.group_like_element_composite_bundle ⟨⟩), (period_domain_axioms.extension_rank_from_structured_element ⟨⟩),
  and_for_large_k.1, (period_domain_axioms.height_properties_axiom_from_structure ⟨⟩), (period_domain_axioms.main_height_axiom_from_structure ⟨⟩)⟩
theorem full_theorem_hypotheses_implies_opaque_prop : full_theorem_hypotheses := ⟨
  (axiom_bundle_implications.implies_axiom_bundle_field_properties_5 ⟨⟩), (axiom_bundle_implications.lie_structure_domain_consistency ⟨⟩), (axiom_bundle_implications.implies_axiom_bundle_field_properties_4 ⟨⟩), (axiom_bundle_implications.field_structure_lie_algebra_invariant_property ⟨⟩), (axiom_bundle_implications.field_structure_slice_set_lattice_property ⟨⟩),
  (axiom_bundle_implications.field_structure_lie_algebra_normalizer_property ⟨⟩), (axiom_bundle_implications.field_property_four_instance ⟨⟩), (axiom_bundle_implications.field_property_five_instance_axiom_bundle_field_properties ⟨⟩), (axiom_bundle_implications.field_property_six_instance_axiom_bundle_field_properties ⟨⟩), (axiom_bundle_implications.finite_centers_finite_from_field ⟨⟩),
  (axiom_bundle_implications.finite_level_set_from_field ⟨⟩), (axiom_bundle_implications.compact_finiteness_from_field ⟨⟩), (axiom_bundle_implications.eigenvalue_invariance_of_set_from_structure ⟨⟩), (axiom_bundle_implications.finite_cover_existence_from_structure ⟨⟩), (axiom_bundle_implications.finite_stratification_from_structure ⟨⟩),
  (axiom_bundle_implications.bounded_lie_approximation_from_structure ⟨⟩), (axiom_bundle_implications.def_base_existence_from_structure ⟨⟩), (axiom_bundle_implications.torsion_base_equivalence_from ⟨⟩), (axiom_bundle_implications.local_dimension_property_from_structure ⟨⟩), (axiom_bundle_implications.normal_subgroup_arc_relation_property_axiom_bundle_field_properties ⟨⟩),
  (axiom_bundle_implications.normal_subgroup_integral_bruhat_cells_property ⟨⟩), (axiom_bundle_implications.analytic_chart_existence_from_structure ⟨⟩), (axiom_bundle_implications.local_uniqueness_decomposition_from_structure ⟨⟩), (axiom_bundle_implications.existence_of_special_submodule_axiom_bundle_field_properties ⟨⟩), (axiom_bundle_implications.analytic_continuation_bound_holds ⟨⟩),
  (axiom_bundle_implications.component_filtration_decomposition_holds ⟨⟩), (axiom_bundle_implications.growth_bound_from ⟨⟩), (axiom_bundle_implications.substructure_chart_polynomial_property_holds ⟨⟩), (axiom_bundle_implications.analytic_function_algebra_closure_axiom_bundle_field_properties ⟨⟩),
  (axiom_bundle_implications.local_embedding_existence ⟨⟩), (axiom_bundle_implications.valuation_construction_via_power_map_axiom_bundle_field_properties ⟨⟩), (axiom_bundle_implications.prime_ideal_chart_decomposition_from_structure_axiom_bundle_field_properties ⟨⟩), (axiom_bundle_consequences.finite_branch_cover_from_opaque_object ⟨⟩), (axiom_bundle_consequences.group_g_property_7 ⟨⟩),
  (axiom_bundle_implications.group_g_property_10 ⟨⟩), (axiom_bundle_implications.subobject_property_three_instance ⟨⟩), (axiom_bundle_implications.subobject_property_four_instance ⟨⟩), (axiom_bundle_implications.automorphic_function_algebra_from_structure ⟨⟩),
  (axiom_bundle_implications.function_space_separation_from ⟨⟩), (axiom_bundle_implications.subfield_pair_construction_from_descent_holds ⟨⟩), (axiom_bundle_implications.prop_b_monic_polynomial_annihilation ⟨⟩), (axiom_bundle_implications.diophantine_group_condition_from_structure_axiom_bundle_field_properties ⟨⟩)⟩
theorem auxiliary_hypotheses_bundle_implies_opaque_prop : auxiliary_hypotheses_bundle_automorphic_transfer_framework := ⟨
  (axiom_bundle_implications.direct_sum_decomposition_existence ⟨⟩), (axiom_bundle_implications.direct_sum_preserves_structure_property ⟨⟩), (axiom_bundle_implications.direct_sum_preserves_base_change_property ⟨⟩), zero_is_symplectic, map_preserves_matrix, field_automorphism_transfer_instance, swap_flag, main_result_lp, zero_w_in_G_zero, embed_to_r_vector,
  (axiom_bundle_implications.expressible_by_small_circuit_property ⟨⟩), (axiom_bundle_implications.tensor_compatibility_under_direct_sum_property ⟨⟩), (axiom_bundle_implications.direct_sum_submodule_correspondence_property ⟨⟩), (axiom_bundle_implications.complementary_submodule_orthogonality_axiom_bundle_field_properties ⟨⟩),
  (axiom_bundle_implications.bounded_subspace_existence_from_object ⟨⟩), (axiom_bundle_implications.nested_property_1 ⟨⟩), (axiom_bundle_implications.norm_bound_annihilator_from_object ⟨⟩), (axiom_bundle_implications.compatibility_K_from ⟨⟩), (axiom_bundle_implications.channel_compatible_equivalence_preservation ⟨⟩),
  (axiom_bundle_implications.linear_map_compatibility_property_axiom_bundle_field_properties ⟨⟩), (axiom_bundle_implications.fraction_ring_abbrev_from_structure ⟨⟩), (axiom_bundle_implications.relation_preservation_under_U_from_object ⟨⟩), (axiom_bundle_implications.field_f_property_1 ⟨⟩), (axiom_bundle_implications.structure_property_1 ⟨⟩),
  (axiom_bundle_implications.invariant_set_trichotomy_on ⟨⟩)⟩
theorem o : main_hypotheses_bundle_automorphic_transfer_framework_2 := ⟨
  (axiom_bundle_implications.annihilator_height_preservation_from_object ⟨⟩), (axiom_bundle_implications.object_implies_property_a7 ⟨⟩), (axiom_bundle_implications.object_implies_property_a8 ⟨⟩), (axiom_bundle_implications.object_implies_property_a9 ⟨⟩), and_for_large_k.2.1, and_for_large_k.2.2,
  (axiom_bundle_consequences.group_g_property_6 ⟨⟩), (period_domain_axioms.trivial_pairwise_comparison_from_structure ⟨⟩), ext_structure_implies_property, schmidt_subspace_bound_via_theorem_a, analytic_function_constant_on_lifts, pair_compat, tag_of, p_adic_main_theorem, fderiv_re_eq_mul_re, almost_complex_lattice_automorphic.Z.A.ramified_prime_divides_discriminant_holds,
  (axiom_bundle_implications.scheme_admissibility_field_axiom_consequences ⟨⟩), cast_to_complex, existence_of_commuting_projection, eval_shift_hom, local_data_update⟩
end automorphic_transfer_framework
