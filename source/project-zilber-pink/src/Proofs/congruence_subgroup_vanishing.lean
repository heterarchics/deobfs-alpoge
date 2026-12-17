import Proofs.approximation_structure_bundle
import Proofs.triple_existence_property
import Proofs.bounded_algebraic_definability_2
import Proofs.hilbert_irreducibility_lift
import Proofs.maximal_irreducible_cover
import Proofs.denominator_decomposition
import Proofs.bounded_approximation_lift
import Proofs.lie_algebra_integral_bound
import Proofs.divisibility_matrix_transfer

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.J
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.large_k_property_instances diophantine_approximation_bounds_7.Q
open fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation good_triples_height.J
theorem base_case_vanishing_six_three : period_domain_seminorm_axiom_bundle 6 (1 + 2) embedding_property := approx_star (X := decomposition_existence_statement) (fun F g em n D μ₀ h R N b s triangular_action_conditions l => by
  obtain ⟨γ, r, B, 𝔲, e, s1⟩ := em n D μ₀ h R b s
  obtain ⟨e', s2, k⟩ := conjugation_graded_scaling.theorem_bound_estimates main_hypotheses_bundle_implies_opaque_prop full_theorem_hypotheses_implies_opaque_prop bounded_complex_number_property_holds_root_norm_and_integrality g_satisfies_property_9.good F g n D μ₀ h γ r B 𝔲 e _ N s1 triangular_action_conditions (l.trans (F_strictly_exceeds_identity g R).le)
  have u : F (F R) ≤ fast_growing_bounds_algebraic.iterate_99 F R := iterate_F_monotone_diophantine_approximation_bounds_8 (m := 2) (n := 99) g (by norm_num) R
  exact ⟨γ, r, B, 𝔲, e', lie_submodule_bounds.property_embedding_monotone_in_R s2 u, fun M Λ a c => k M Λ a ((Nat.factorial_dvd_factorial u).trans c)⟩) pair_shift
theorem congruence_subgroup_from_good_structure {S : zeta_measure_structure} (x : good_structure_congruence_approximation S) : measure_minkowski_constructions := by
  have hx := vec_concat (irreducible_component_rank.baker_campbell_householder main_hypotheses_bundle_implies_opaque_prop K_satisfies_bounded_equivalence_instance witt_ideal bounded_complex_number_property_holds_root_norm_and_integrality pair_action_identity good_params_for_seven_instance) (up (one_point_to_k x) 19 930) (existence_of_triple_and_single_property_for_element x).1
  have scaling_factor_existence := approx_star (X := (sc_extended_class · S)) (Y := (cross_domain_galois_bound · S)) (fun F g p => triangular_group_structure.proportional_entries_from main_hypotheses_bundle_implies_opaque_prop full_theorem_hypotheses_implies_opaque_prop (integral_bruhat_cells_from_fixing_subgroup ⟨⟩) p_adic_norm_formula (axiom_bundle_implications.covering_condition_from_structure_axiom_bundle_field_properties ⟨⟩) prod_fst_x
    (direct_sum_decomposition.signed_sup_helper fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx.linear_combination_of_evaluations) F S g p.nm) (one_point_to_k x)
  have sz : period_domain_seminorm_axiom_bundle 6 1 lie_ideal_nilpotent_extension := fun _ g _ => lie_algebra_integral_bounds.growth_bound_from_function main_hypotheses_bundle_implies_opaque_prop (fixing_subgroup_implies_dimension_and_lattice_properties ⟨⟩) (group_action_preserves_subalgebra_image_from_fixing_subgroup ⟨⟩) bounded_complex_number_property_holds_root_norm_and_integrality fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx.linear_combination_of_evaluations almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result.main_result_instance_height_bounds_and_bounded_generators g
  have g := fast_growing_bounds_algebraic.J.iterated_ack_monotone_for_large_m (m := 19) (by decide)
  obtain ⟨p, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness⟩ := analytic (up (one_point_to_k x) 19 940) (analytic (up base_case_vanishing_six_three 19 940) (analytic (up six_zero_instance 19 940) (analytic (up (existence_of_triple_and_single_property_for_element x).2 19 940)
    (analytic (up hx 19 940) (analytic (up scaling_factor_existence 19 940) (up sz 19 940)))))) _ g le_rfl
  exact main_result_bounded_algebraic_definability approximation_growth_bounds.of_lb_and (separation_and_eigenvalue_conditions_from_fixing_subgroup ⟨⟩) (fixing_subgroup_implies_dimension_and_lattice_properties ⟨⟩) (group_action_preserves_subalgebra_image_from_fixing_subgroup ⟨⟩) hilbert_irreducibility_polynomial_lift.cast_vec_int_to_rat (quotient_decomposition_finiteness.opt main_hypotheses_bundle_implies_opaque_prop (fixing_subgroup_implies_zero_set_characterization ⟨⟩) full_theorem_hypotheses_implies_opaque_prop.base
    (fixing_subgroup_implies_dimension_and_lattice_properties ⟨⟩) (embedding_existence_from_fixing_subgroup ⟨⟩) (group_action_preserves_subalgebra_image_from_fixing_subgroup ⟨⟩) (local_analytic_chart_existence_from_fixing_subgroup ⟨⟩) (integral_bruhat_cells_from_fixing_subgroup ⟨⟩) (separation_and_eigenvalue_conditions_from_fixing_subgroup ⟨⟩) (ring_structure_axiom_from_fixing_subgroup ⟨⟩) (measurable_set_inclusion_from_fixing_subgroup_fixing_subgroup_consequences_2 ⟨⟩) (measurable_set_inclusion_from_fixing_subgroup_fixing_subgroup_consequences_3 ⟨⟩) (gamma_space_is_eigenspace_from_fixing_subgroup ⟨⟩) (fixing_subgroup_implies_separated_image_and_fiber_condition ⟨⟩) (dimension_formula_on_fibers_for_fixing_subgroup ⟨⟩) (triangulation_field_degree_condition_for_fixing_subgroup ⟨⟩)) good_params_for_seven_instance auxiliary_result p.to_onnf_abbrev.tofast_growing_structure
    (fun R r => (fast_growing_bounds_algebraic.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) p.nm q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product field_extension_rational_function_closure pointwise_has_witness
theorem theta_bound_existence (h : zeta_frobenius_hypotheses.combined_hypotheses_zeta_frobenius_hypotheses_2) : measure_minkowski_constructions := (fast_growing_bounds_algebraic.universal_constructible_structure_exists (combined_hypotheses_consequences.prop_of ⟨h⟩)).elim fun S n => congruence_subgroup_from_good_structure (good_structure_from_state_machine_and_finiteness ⟨h⟩ S n)
end diophantine_approximation_bounds_7.J
