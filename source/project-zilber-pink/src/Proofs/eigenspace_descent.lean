import Proofs.theorem_hypotheses_bundle
import Proofs.fixing_subgroup_conclusions
import Proofs.ball_inclusion_dichotomy
import Proofs.group_rep_closure_2
import Proofs.countable_analytic_group_repr
import Proofs.height_bound_generators

set_option autoImplicit false
namespace diophantine_height_bound.large_k_property_instances
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.large_k_property_instances
theorem weighted_assignment_eval : full_theorem_hypotheses_bundle :=
  ⟨main_hypotheses_bundle_implies_opaque_prop, full_theorem_hypotheses_implies_opaque_prop, auxiliary_hypotheses_bundle_implies_opaque_prop, period_domain_axioms.prop_holds_axiom_bundle_derivations_5 ⟨⟩, period_domain_axioms.derive_sym_action_and_group_cocycle ⟨⟩, period_domain_axioms.rational_point_modular_growth_from_axioms ⟨⟩, automorphic_forms_lie_algebra.complex_structure_analytic_matrices.lifted_char_poly_eval extension_separation_properties.special_mu_set extension_separation_properties.surj_onto_image, o.en, A.symplectic_block_from_XZ full_theorem_hypotheses_implies_opaque_prop, analytic_coordinate_subalgebra.map_to_V main_hypotheses_bundle_implies_opaque_prop,
    A.property_analytic_functions_and_invariant_measures_3 main_hypotheses_bundle_implies_opaque_prop full_theorem_hypotheses_implies_opaque_prop, fixing_subgroup_implies_zero_set_characterization ⟨⟩, fixing_subgroup_implies_vanishing_order_transfer ⟨⟩, fixing_subgroup_implies_dimension_and_lattice_properties ⟨⟩, analytic_parametrization_for_fixing_subgroup ⟨⟩, analytic_continuation_from_fixing_subgroup ⟨⟩, theorem_k_sublattice_dimension_bound ⟨⟩, compact_intersection_finiteness_for_fixing_subgroup ⟨⟩, finite_covering_from_fixing_subgroup ⟨⟩, bounded_lattice_enumeration_from_fixing_subgroup ⟨⟩, density_of_rational_ratio_points_for_fixing_subgroup ⟨⟩, ratio_rationality_condition_for_fixing_subgroup ⟨⟩,
    theorem_g_extension_compatibility ⟨⟩, finite_set_linear_traversal_for_fixing_subgroup_groups ⟨⟩, theorem_i_period_conjecture ⟨⟩, main_counting_bound_for_contains_fixing_subgroup ⟨⟩, commutant_conjugation_preserves_invariant_for_contains_fixing_subgroup ⟨⟩, finite_epsilon_approximation_for_contains_fixing_subgroup ⟨⟩, approximation_transfer_for_contains_fixing_subgroup ⟨⟩, group_action_preserves_subalgebra_image_from_fixing_subgroup ⟨⟩, integral_bruhat_cells_from_fixing_subgroup ⟨⟩, separation_and_eigenvalue_conditions_from_fixing_subgroup ⟨⟩, bounded_rational_approximation_from_fixing_subgroup ⟨⟩, matrix_factorization_from_fixing_subgroup ⟨⟩,
    decomposition_bound_from_fixing_subgroup ⟨⟩, diophantine_approximation_for_fixing_subgroup ⟨⟩⟩
theorem of_lb_and {k : ℕ} (hk : 6 ≤ k) : symplectic_structure k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have f := good_triples_height.J.G_property_n_plus_one (n := n) (by omega)
  exact diophantine_height_bound.of_lb_and weighted_assignment_eval ⟨f.good, f.simultaneous_vanishing_point, f.pair, f.as⟩ (root_system_extension_property theta_series_lie_algebra.good_uniformization_hypotheses.row_at_label (period_domain_axioms.ext_property_holds ⟨⟩) f.good)
theorem successor_x {k : ℕ} (hk : 7 ≤ k) : descent_data_centralizer_adjoin_approximation k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact diophantine_height_bound.successor_x weighted_assignment_eval (of_lb_and (by omega)) (of_lb_and (by omega))
theorem and_for_large_k {k : ℕ} (hk : 8 ≤ k) (S : zeta_measure_structure) (e : bounded_N_property S) : property_diophantine_bound k S ∧ lie_ideal_chart_cover_axioms_bundle k S :=
  diophantine_height_bound.and_for_large_k weighted_assignment_eval hk (of_lb_and (by omega)) (good_triples_height.J.max_distance good_triples_height.J.group_representation_closure_property_holds good_triples_height.J.finite_ideal_generator_completeness_group_representation_bounds) (good_triples_height.J.hb good_triples_height.J.finite_ideal_generator_completeness_group_representation_bounds)
    (fun _ _ l => good_triples_height.L.bounded_degree_property_under_ext_galois (period_domain_axioms.ext_field_of_complex_span_from_structure ⟨⟩) (period_domain_axioms.prop_a4_of ⟨⟩) good_triples_height.J.good_triples_structure_bound (l.mono (by omega) le_rfl)) S
    (term_kyxwvn ⟨⟩ S e) (height_growth_bound_for_all_S_under_contains_fixing_subgroup ⟨⟩ S) (opaque_implication_to_fixing_subgroup_consequences_2 ⟨⟩ S e) (o.cast_to_complex S e)
end diophantine_height_bound.large_k_property_instances
