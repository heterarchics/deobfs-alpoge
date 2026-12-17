import Mathlib
import Proofs.equivariant_frame_existence
import Proofs.uniformization_height_bound
import Proofs.uniformization_hypotheses
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure branch_cover_hypotheses_bundle : Prop where
  branch_cover_hyp : hypotheses_for_branch_cover
  constancy_hyp : hypotheses_for_constancy
  main_implication_denominator : goal_d
  main_implication_invariance_2 : main_implication_invariance
  negligible_implication : main_implication_negligible
  matrix_bound : main_implication_matrix_bound
  subharmonic_implication : main_implication_subharmonic_good_uniformization_hypotheses_2
  special_repr_impl : special_representations_implication
  hHT : main_conjecture_chain_4
  decomp_implication_2 : decomposition_implication_good_uniformization_hypotheses_2
  analytic_const_impl : analytic_constant_implication
  main_implication_13 : main_implication_chain_good_uniformization_hypotheses_2
  main_implication_10 : main_implication_chain_1_good_uniformization_hypotheses_3
  h_main_implication_10 : main_implication_chain_2_good_uniformization_hypotheses_3
  main_implication_12 : false_case_hypothesis_bundle
  h_param_scheme : complex_torus_lattice
  repr_implies_invariance : representation_implies_submodule_invariance
  implication_chain_13 : main_implication_chain_4_good_uniformization_hypotheses
  rational_submodule_ext : pair_to_lie_eval
  main_implication_7 : main_implication_chain_1_good_uniformization_hypotheses_2
  main_implication_6 : main_implication_chain_2_good_uniformization_hypotheses_2
  h_main_implication_8 : main_implication_chain_3_good_uniformization_hypotheses_2
  coboundary_exists : coboundary_representative_existence
  hD0 : trace_orthogonality_main_hypotheses
  diff_span_inv_hyp : difference_span_invariance_hypotheses
  implies_sum_bounds : decomposition_main_hypotheses
  stabilizer_bound : stabilizer_bound_hypotheses_good_uniformization_hypotheses_2
  bilinear_vanishing_hyp : bilinear_vanishing_main_hypotheses
  inv_decomp_hypotheses : invariant_decomposition_hypotheses
  cocycle_vanishing_2 : cocycle_vanishing_hypotheses
  commutator_decomp_hyp : commutator_decomposition_hypotheses
  period_map_main_implication_2 : period_map_main_implication
  trace_ineq_bound : trace_inequality_bound_good_uniformization_hypotheses
  main_theorem_chain_2 : main_theorem_chain_one_good_uniformization_hypotheses
  main_theorem_chain : main_theorem_chain_three
  period_map_consequence : hypothesis_chain_a_to_period_map_consequence
  h_charpoly_equality : hypothesis_chain_b_to_charpoly_equality
  h_parametric_algebraicity : hypothesis_chain_c_to_parametric_algebraicity
  analytic_lift_chain : multivariable_analytic_lift_hypothesis_chain
  lie_scalar_nonzero_chain : lie_algebra_scalar_nonzero_hypothesis_chain
  lie_membership_chain : span_range_lie_membership_hypothesis_chain
  fixed_point_implication_2 : fixed_point_implication
  central_elem_decomp : central_element_decomposition_hypothesis_chain
  eval_agreement : evaluation_agreement_hypothesis_chain
  symplectic_action_chain : symplectic_action_hypothesis_chain
  lift_decomp_prop : lift_decomposition_property
  nonzero_set_preconnected_2 : nonzero_set_preconnected
  prime_ideal_locus : prime_ideal_zero_locus_existence
  subalgebra_from_hypotheses_2 : subalgebra_from_hypotheses
  conjunction_of_hyp : main_conjunction_of_hypotheses_good_uniformization_hypotheses
  growth_bound : growth_bound_from_hypotheses_good_uniformization_hypotheses
  exponential_bound : exponential_bound_from_hypotheses_good_uniformization_hypotheses
  subalg_membership_hyp : subalgebra_membership_from_hypotheses
  inverse_subalgebra : inverse_subalgebra_from_hypotheses
  det_property : determinant_property_from_hypotheses
  main_hypothesis_2 : main_hypothesis_chain_good_uniformization_hypotheses
  analytic_ext_prop : analytic_extension_property_good_uniformization_hypotheses
  diff_implies_analytic : differentiable_implies_analytic_good_uniformization_hypotheses
  chart_reduction : chart_reduction_hypotheses
  periodic_point_hyp : periodic_point_hypotheses
  equivariant_under_iso : equivariant_under_linear_iso
  nonsingular_ext_prop : nonsingular_extension_property
  noetherian_factorization : noetherian_implies_factorization
  trans_deg_bound : transcendence_degree_bound_good_uniformization_hypotheses_3
  analytic_inverse_zero_set : analytic_inverse_implies_zero_set_algebraicity
  implies_local_inverse : hypotheses_imply_local_inverse
  matrix_connection : noetherian_implies_matrix_connection_good_uniformization_hypotheses
  noetherian_implies_local_constancy : noetherian_implies_local_constancy_good_uniformization_hypotheses
  implies_density : implies_density_from_prior
  span_implication : analytic_span_implication
  lin_indep_eigenvalue : linear_independence_and_eigenvalue_property_good_uniformization_hypotheses_3
  algebraic_transfer : algebraic_transfer_implication
structure Ext : Prop where
  cocycle_x : group_action_analytic_cocycle
  analytic_lift : analytic_lift_along_path
  monotone_growth_cond : galois_module_decomposition
  lattice_domain_bound : lattice_fundamental_domain_bound
  hK2 : subharmonic_constancy
  nonvanishing_set_connected : nonvanishing_set_connected_symmetric_matrix_foundation
  analytic_image_bound_2 : analytic_image_bound
  hJ1 : galois_sum_bound
  hJ2 : s_unit_equation_bound
  modular_estimates_2 : strip_domain_existence
  extension_defect : beta_representation_prop
  conjecture_main_3 : conjecture_main
  threshold_bound_indexing_construction : derivation_integrality
  local_diffeomorphism_2 : local_diffeomorphism_consequences
  residue_ring_hom : residue_ring_homomorphism
  ext_2 : exists_representations_on_product
  uniform_nonvanishing_bound : uniform_nonvanishing_bound_abc_approximation_bounds_2
  nilpotency_transfer : lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2
  coeff_map_3 : matrix_quadratic_form_bounds.good_uniformization_hypotheses.coeff_map_ideal_image
  lie_subalgebra_chain : lie_subalgebra_prime_chain
  seminorm_axioms_2 : seminorm_axioms
  symplectic_embedding_axioms_2 : symplectic_embedding_axioms
  hL2 : symplectic_action_axiom
  orbit_decomposition_axioms_2 : orbit_decomposition_axioms
  axiom_equivariance_3 : axiom_equivariance
  complex_conjugation_axioms_2 : complex_conjugation_axioms
  h_symplectic_axioms : symplectic_action_axioms_theta_series_lie_algebra
  stabilizer_axioms_2 : stabilizer_classification_axioms
  main_existence : analytic_selection_on_convex_set
  pade_approx_main : pade_approximation_main
  galois_gl_finite_fiber_4 : galois_gl_finite_fiber
  galois_ring_of_int : matrix_quadratic_form_bounds.main_rank_bound
  valuation_bound_submodule_2 : triangular_action_conditions
  gram_det : gram_matrix_determinant
  complexification_tensor_lift_2 : inverse_sq_list
  sl2_module : theta_series_lie_algebra.germ_valuation_axioms
  orbit_stabilizer_axioms_2 : orbit_stabilizer_axioms
  ps_val_galois : measurable_bounded_measurable_bounded_integrability
  orbit_separation : prop_canonical_bound
  diff_order_3 : matrix_quadratic_form_bounds.differential_order
  alg_indep_sym_matrix : finite_algebraic_independence_extraction_symmetric_matrix_foundation_2
  symmetric_matrix_foundation_4 : common_multiple_existence_symmetric_matrix_foundation_3
  analytic_inverse_symmetric : analytic_inverse_function_theorem_symmetric_matrix_foundation_3
  spectrum_map_comp_2 : matrix_quadratic_form_bounds.good_uniformization_hypotheses.zero_sum_existence
  spectrum_map_composition : solve_linear_system
  zmod_two_2 : zmod_two
  ext_3 : uniform_scaling_bound
  relation_degree_field : pushout_property
  analyticity_derivative : theta_analyticity_and_derivative
  commutator_relation : commutator_relation_e_d
  commutator_relation_2 : commutator_relation_h_d
  fderiv_denom_id_2 : fderiv_denominator_identity
  zariski_dense_ext : analytic_zariski_dense_extension
  base_data_prop : base_data_existence_prop
  rational_point_growth : rational_point_modular_growth
  connected_component_subgroup_2 : matrix_quadratic_form_bounds.good_uniformization_hypotheses.connected_component_subgroup
  etale_lifting_3 : etale_lifting
  analytic_approx : matrix_quadratic_form_bounds.good_uniformization_hypotheses.analytic_diophantine_approximation
  hN1 : height_bound_implications
  prime_ideal_div_tools : prime_ideal_divisibility_tools
  ext_nonempty_x : nonempty_extension_existence_symmetric_matrix_foundation
  second_ext_existence : nonempty_second_extension_existence
  solution_properties_2 : solution_properties
  field_extension_transfer : field_extension_ideal_transfer
  sl2_triple_module_conv : matrix_quadratic_form_bounds.good_uniformization_hypotheses.germ_valuation_axioms
  h_analytic_deriv : analytic_derivative_vanishing
  norm_slice_decomp : norm_slice_decomposition
  orbit_topology : orbit_topology_axioms
  coord_projection_conv : surjectivity_from_section
  norm_is_seminorm_3 : norm_is_seminorm
  valuation_etale_compat : matrix_quadratic_form_bounds.good_uniformization_hypotheses.eigenvalue_bound_set
  ideal_power_membership : bilinear_trace_bound
  analytic_range_containment_2 : analytic_range_containment
  theta_log_deriv_alg : frame_orthogonality_property

theorem ext_implies_conjunction (r : branch_cover_hypotheses_bundle) (e : Ext) : (main_conjecture_unfolded ∧ nonvanishing_lie_ideal_bound ∧ lie_algebra_decomposition_property_theta_series_lie_algebra ∧ finite_chart_cover) ∧ existence_of_good_structure ∧ minimality_of_lie_algebra ∧ cocycle_vanishing :=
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
  have nonvanishing_bound : nonvanishing_lie_ideal_bound := alternative_hypothesis_chain_conclusion e.hN1 e.prime_ideal_div_tools e.ext_nonempty_x e.second_ext_existence e.solution_properties_2 e.field_extension_transfer e.sl2_triple_module_conv e.h_analytic_deriv e.norm_slice_decomp e.orbit_topology period_map_consequence h_finite_cover_2 main_conclusion_5
  have prime_ideal_chart_decomp : prime_ideal_zero_locus_covering := main_theorem_implication_chain_group_action_analytic_solution e.alg_indep_sym_matrix e.symmetric_matrix_foundation_4 e.spectrum_map_comp_2 e.connected_component_subgroup_2 e.lattice_domain_bound e.spectrum_map_composition e.ext_3 e.coord_projection_conv
  have main_theorem_chain : minimality_of_lie_algebra := r.main_theorem_chain e.hL2 e.pade_approx_main e.axiom_equivariance_3 e.seminorm_axioms_2 e.symplectic_embedding_axioms_2 e.complex_conjugation_axioms_2 e.h_symplectic_axioms e.stabilizer_axioms_2
  have lie_decomposition : lie_algebra_decomposition_property_theta_series_lie_algebra := main_hypothesis_chain_1_holds e.base_data_prop e.orbit_stabilizer_axioms_2 e.ps_val_galois e.orbit_separation e.cocycle_x prime_ideal_locus conjunction_of_hyp lift_decomp_prop prime_ideal_chart_decomp h_good_structure main_theorem_chain
  have h_charpoly_equality : auxiliary_condition_b := r.h_charpoly_equality e.modular_estimates_2 e.complex_conjugation_axioms_2 period_map_main_implication_2
  have nonsingular_ext_prop : nonsingular_extension_property := r.nonsingular_ext_prop
  have noetherian_factorization : noetherian_operators_existence := r.noetherian_factorization nonsingular_ext_prop
  have trans_deg_bound : transcendence_degree_bound_good_uniformization_hypotheses_3 := r.trans_deg_bound
  have analytic_inverse_zero_set : analytic_zero_set_algebraicity := r.analytic_inverse_zero_set e.analytic_inverse_symmetric
  have matrix_connection : matrix_connection_existence := r.matrix_connection noetherian_factorization
  have noetherian_implies_local_constancy : witt_vector_subring_of_subring := r.noetherian_implies_local_constancy noetherian_factorization
  have implies_density : density_of_submonoid_orbit := r.implies_density e.extension_defect noetherian_factorization noetherian_implies_local_constancy
  have span_implication : norm_completeness_condition := r.span_implication e.extension_defect e.threshold_bound_indexing_construction e.valuation_bound_submodule_2 e.norm_is_seminorm_3
  have lin_indep_eigenvalue : linear_independence_and_eigenvalue_property_good_uniformization_hypotheses_3 := r.lin_indep_eigenvalue
  have implies_local_inverse : local_analytic_inverse_existence_good_uniformization_hypotheses := r.implies_local_inverse e.cocycle_x e.analytic_inverse_symmetric
  have algebraic_transfer : algebraic_independence_transfer_property := r.algebraic_transfer e.extension_defect e.threshold_bound_indexing_construction e.valuation_etale_compat e.ideal_power_membership e.h_analytic_deriv nonsingular_ext_prop noetherian_factorization implies_local_inverse
  have finite_chart_cover_2 : finite_chart_cover := main_theorem_hypothesis_chain_conclusion_good_uniformization_hypotheses e.hL2 e.axiom_equivariance_3 e.symplectic_embedding_axioms_2 e.orbit_stabilizer_axioms_2 e.h_symplectic_axioms e.orbit_topology e.analytic_range_containment_2 e.theta_log_deriv_alg e.base_data_prop e.ps_val_galois e.valuation_bound_submodule_2 period_map_consequence h_charpoly_equality main_theorem_chain h_finite_cover_2 main_conclusion_5 noetherian_factorization trans_deg_bound analytic_inverse_zero_set matrix_connection implies_density span_implication lin_indep_eigenvalue algebraic_transfer
  ⟨⟨h_lattice_bound_3, nonvanishing_bound, lie_decomposition, finite_chart_cover_2⟩, h_good_structure, main_theorem_chain, cocycle_vanishing_2⟩

end theta_series_lie_algebra.good_uniformization_hypotheses
