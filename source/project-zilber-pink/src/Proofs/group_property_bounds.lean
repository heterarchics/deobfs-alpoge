import Proofs.period_domain_axioms
import Proofs.main_conjecture_uniform_bound
import Proofs.euler_bound_inductive_step
import Proofs.lattice_evaluation_properties
import Proofs.tate_curve_property
import Proofs.degree_height_lower_bound
import Proofs.algebraic_independence_heights_2
import Proofs.submodule_growth_galois
import Proofs.opaque_bound_implication
import Proofs.level_six_conjunction
import Proofs.poly_growth_bounds_2

set_option autoImplicit false

namespace good_triples_height.J
open matrix_quadratic_form_bounds period_domain_axioms

theorem G_has_property : G.euler_bound_universal_statement :=
  G.euler_bound_universal_proved (axiom_bundle_derivations.axiom_bundle_derives_period_domain_axiom ⟨⟩) (axiom_bundle_derivations.derive_symplectic_action_axiom ⟨⟩) (axiom_bundle_derivations.derive_sym_action_and_group_cocycle ⟨⟩) (axiom_bundle_derivations.derive_lie_subalgebra_closure_and_nilpotency_transfer ⟨⟩)
    (axiom_bundle_derivations.analytic_closure_implies_lie_subalgebra_propagation ⟨⟩) (axiom_bundle_derivations.lie_algebra_local_bound_local_chart_construction ⟨⟩) (axiom_bundle_derivations.prop_1_x ⟨⟩) (axiom_bundle_derivations.bounded_coeff_degree_bound_from_axioms ⟨⟩)

theorem good_triples_structure_bound : main_prop_statement_good_triples_height :=
  G.main_conclusion_under_bijection_hypotheses (axiom_bundle_derivations.axiom_bundle_derives_period_domain_axiom ⟨⟩) (axiom_bundle_derivations.derive_symplectic_action_axiom ⟨⟩) (axiom_bundle_derivations.derive_sym_action_and_group_cocycle ⟨⟩) (axiom_bundle_derivations.derive_lie_subalgebra_closure_and_nilpotency_transfer ⟨⟩)
    (axiom_bundle_derivations.analytic_closure_implies_lie_subalgebra_propagation ⟨⟩) (axiom_bundle_derivations.lie_algebra_local_bound_local_chart_construction ⟨⟩) (axiom_bundle_derivations.prop_1_x ⟨⟩) (axiom_bundle_derivations.bounded_coeff_degree_bound_from_axioms ⟨⟩) (approximation_growth_bounds.J.finset_membership_characterization)
    (gaussian_sum_period_domain.frame_with_hypothesis_implies approximation_growth_bounds.J.frame_structure_instance approximation_growth_bounds.def_complement_element.lie_subalgebra_divisibility_bound_bilinear_form_shift_operator_2) (approximation_growth_bounds.def_complement_element.eqn (axiom_bundle_derivations.finite_zero_set_completeness_axiom_bundle_derivations ⟨⟩) approximation_growth_bounds.def_complement_element.cut) (approximation_growth_bounds.J.alternative_bound_from_bundle_holds)

theorem G_property_n_plus_one {n : ℕ} (hn : 5 ≤ n) : G.correlation_vanishing_condition (n + 1) :=
  have e2_product_positive := composite_prop_bundle_1_holds ⟨⟩
  have l := span_of_characteristic_functions_holds_for_structured_element ⟨⟩
  have b := composite_bundle_4_from_struct ⟨⟩
  have go := G.property_for_k_ge_5 G_has_property (hn.trans n.le_succ)
  have al := theta_series_lie_algebra.C.main_property_symmetric_algebra_coefficients e2_product_positive l b.hB1 go b.ps_val_galois b.sigma_invariance b.galois_equivariance b.density_of_good_elements b.orbit_separation b.transc_rank_props
  have fa := theta_series_lie_algebra.good_uniformization_hypotheses.combined_conclusions_from_main_hypothesis theta_series_lie_algebra.good_uniformization_hypotheses.row_at_label (ext_property_holds ⟨⟩) go
  have ju := theta_series_lie_algebra.main_construction_step_theta_series_lie_algebra e2_product_positive l (composite_bundle_three_from_struct ⟨⟩) b (group_like_element_composite_bundle ⟨⟩) go al fa.1
  have cons_vector_def := theta_series_lie_algebra.property_theta_series_lie_algebra_3 e2_product_positive l b go al
  ⟨go, theta_series_lie_algebra.C.property_symmetric_algebra_coefficients e2_product_positive l b.hB1 go b.ps_val_galois b.orbit_separation, al, theta_series_lie_algebra.C.successor_property e2_product_positive l b.hB1 (G.property_for_k_ge_5 G_has_property hn) b.ps_val_galois b.galois_equivariance b.orbit_separation,
    fa.1, fa.2, ju, cons_vector_def, theta_series_lie_algebra.property_transfer_theta_series_lie_algebra e2_product_positive l b go ju cons_vector_def, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K.base_case_property_valuation_height_approximation _⟩

theorem G_property_6 : G.correlation_vanishing_condition 6 := G_property_n_plus_one le_rfl
theorem G_property_7 : G.correlation_vanishing_condition 7 := G_property_n_plus_one (by norm_num)
theorem g_satisfies_property_8 : G.correlation_vanishing_condition 8 := G_property_n_plus_one (by norm_num)
theorem g_satisfies_property_9 : G.correlation_vanishing_condition 9 := G_property_n_plus_one (by norm_num)
theorem h_satisfies_property_at_20 : H.number_field_height_bound_height_growth_bounds_2 (approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 20) := G.property_holds_for_20 (axiom_bundle_derivations.bounded_coeff_degree_bound_from_axioms ⟨⟩)
theorem iterated_triple_composition_bound : H.height_bound_algebraic_values := G.property_holds_euler_bound_properties_2 (main_height_axiom_from_structure ⟨⟩)
theorem action_preserves_membership : H.product_in_number_field := G.full_rank_square_matrix_invertible G_property_7.valuation_root_prop
theorem galois_bounded_degree_bound_instance : L.bounded_degree_bound_diophantine_approximation_bounds_2 := L.galois_bounded_degree_bound_instance (ext_field_of_complex_span_from_structure ⟨⟩) (prop_a4_of ⟨⟩) good_triples_structure_bound
theorem lw_from_8 (g M : ℕ) (l : OpSubgroupStructure 8 g M) : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.Lw g M := G.lw_property_from_characterization G_has_property approximation_growth_bounds.J.finset_membership_characterization (l.mono (by norm_num) le_rfl)
  (L.bounded_degree_property_under_ext_galois (ext_field_of_complex_span_from_structure ⟨⟩) (prop_a4_of ⟨⟩) good_triples_structure_bound (l.doubling.mono (by norm_num) le_rfl))
theorem lie_algebra_integral_approximation_main : theta_series_lie_algebra.lie_algebra_integral_approximation :=
  theta_series_lie_algebra.pade_approximation_main.lie_algebra_integral_approximation_main (axiom_bundle_derives_period_domain_axiom ⟨⟩) (derive_symplectic_action_axiom ⟨⟩) (prop_7_2 ⟨⟩) (prop_15_axiom_bundle_derivations ⟨⟩) (prop_16_axiom_bundle_derivations ⟨⟩) (seminorm_axioms_instance ⟨⟩) (symplectic_embedding_axioms_instance ⟨⟩)
    (orbit_decomposition_axioms_hold ⟨⟩) (prop_a_holds_period_domain_axioms ⟨⟩) (prop_b_holds_period_domain_axioms ⟨⟩) (prop_c_holds_period_domain_axioms ⟨⟩) (prop_d_holds ⟨⟩)
theorem lie_algebra_dual_basis_bound_main : theta_series_lie_algebra.lie_algebra_dual_basis_bound :=
  theta_series_lie_algebra.pade_approximation_main.lie_algebra_dual_basis_bound_main (axiom_bundle_derives_period_domain_axiom ⟨⟩) (derive_symplectic_action_axiom ⟨⟩) (prop_7_2 ⟨⟩) (prop_15_axiom_bundle_derivations ⟨⟩) (prop_16_axiom_bundle_derivations ⟨⟩) (seminorm_axioms_instance ⟨⟩) (symplectic_embedding_axioms_instance ⟨⟩)
    (orbit_decomposition_axioms_hold ⟨⟩) (prop_a_holds_period_domain_axioms ⟨⟩) (prop_b_holds_period_domain_axioms ⟨⟩) (prop_c_holds_period_domain_axioms ⟨⟩) (prop_d_holds ⟨⟩)

structure composite_structure : Prop where
  iso : def_conjecture_hypothesis_coercions_4
  finite_ideal_generator_completeness_group_representation_bounds : finite_ideal_generator_completeness_good_triples_height
  finsupp_of_tuple : analytic_continuation_principle_good_triples_height
  auxiliary_result_J : dimensional_cardinality_bound
  hb : bounded_approximation_lie_algebra
  max_distance : main_bessel_function_bound
  main_nilpotency_result : pointwise_degree_bound
  sl : lie_subalgebra_decomposition_existence
  pair : bilinear_ideal_membership_condition
  arithmetic_condition_from_level_orbit_closure_and_subspace_codimension : main_theorem_implication_chain_good_triples_height
  global_result_from_h0 : main_conjunction_of_hypotheses_good_triples_height
  size : ∀ g M r 𝔲 (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) R, OpSubgroupStructure 9 g M → size_bound_condition_good_triples_height g r M R → D.bound_predicate (theta_series_lie_algebra.extended_siegel_domain g r) (approximation_growth_bounds.E 9 R)

theorem implies_group_representation_bounds_2 (c : analytic_continuation_principle_good_triples_height) : bounded_counting_condition :=
  S.implies_group_representation_bounds_2 approximation_growth_bounds.of_lb_and (composite_prop_bundle_1_holds ⟨⟩) (span_of_characteristic_functions_holds_for_structured_element ⟨⟩) (composite_bundle_4_from_struct ⟨⟩) N.reduction_main_conjunction_holds_siegel_theta_bound_2 good_triples_structure_bound c G_property_6.alg lie_algebra_dual_basis_bound_main

theorem implies_group_representation_bounds_3 (o : composite_structure) : instantiated_finiteness_property :=
  main_consequence_finiteness_and_bound (complex_matrix_G_holds_for_structured_element ⟨⟩) (G.orbit_closure_of_point_orbit_is_arithmetic g_satisfies_property_9.alg o.size)
    (o.global_result_from_h0 K.h_mu_property o.iso o.finite_ideal_generator_completeness_group_representation_bounds o.auxiliary_result_J o.main_nilpotency_result (o.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension o.auxiliary_result_J o.hb o.max_distance) o.sl o.pair) (implies_group_representation_bounds_2 o.finsupp_of_tuple)
    (A.all approximation_growth_bounds.of_lb_and (admissible_valuation_almost_finite_zeros ⟨⟩))

theorem property_from_good (o : composite_structure) : main_theorem_matrix_variety ∧ main_theorem_lie_variety :=
  theta_series_lie_algebra.siegel_parabolic_covering.good_implies_target (composite_prop_bundle_1_holds ⟨⟩) (span_of_characteristic_functions_holds_for_structured_element ⟨⟩) (composite_bundle_three_from_struct ⟨⟩) (composite_bundle_4_from_struct ⟨⟩) (main_conjecture_unfolded_from_structure ⟨⟩) good_triples_structure_bound G_property_6.alg G_property_6.simultaneous_vanishing_point
    (implies_group_representation_bounds_3 o)

end good_triples_height.J
