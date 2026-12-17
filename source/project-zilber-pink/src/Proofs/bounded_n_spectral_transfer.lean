import Proofs.valuation_finiteness
import Proofs.axiom_bundle_transcendence

set_option autoImplicit false
namespace axiom_bundle_implications

theorem S_squared_difference_bound : almost_complex_lattice_automorphic.derivation_basis_structure.p_adic_data_structure :=
  have o : axiom_bundle := ⟨⟩
  ⟨height_submodule_existence_from_axioms o, field_prop_2_threshold_at_least_one_from_axioms o, field_prop_3_main_conclusion_with_hypotheses_from_axioms o, field_prop_4_dimension_equals_height_from_axioms o, main_implication_statement_from_axioms o, prop_F_holds_axiom_bundle_derivations_3 o, prop_F_holds_axiom_bundle_derivations_4 o, prop_F_holds_axiom_bundle_derivations_6 o, prop_F_holds_axiom_bundle_derivations_8 o,
    prop_F o, prop_f1_implies_eventual_algebraicity o, countable_subfield_galois_property_axiom_bundle_derivations o, implies_axiom_bundle_field_properties_4 o, field_structure_lie_algebra_invariant_property o, field_structure_slice_set_lattice_property o, field_structure_lie_algebra_normalizer_property o, field_property_four_instance o, field_property_five_instance_axiom_bundle_field_properties o,
    field_property_six_instance_axiom_bundle_field_properties o, minimal_set_characterization_from_structure o, normal_subgroup_arc_relation_property_axiom_bundle_field_properties o, def_base_existence_from_structure o, local_dimension_property_from_structure o, torsion_base_equivalence_from o, finite_cover_existence_from_structure o, bounded_lie_approximation_from_structure o, structure_property_2 o,
    diophantine_group_condition_from_structure_axiom_bundle_field_properties o, automorphic_function_algebra_from_structure o, function_space_separation_from o, subobject_property_three_instance o, object_implies_property_b2 o, prop_e_subgroup_bound_via_pairing o, growth_bound_and_summability_from o, direct_sum_preserves_base_change_property o,
    bounded_subspace_existence_from_object o, complementary_submodule_orthogonality_axiom_bundle_field_properties o⟩
theorem cast_to_complex (h : ∀ S, almost_complex_lattice_automorphic.bounded_N_property S) : ∃ S, almost_complex_lattice_automorphic.trivial_spectrum S := Nonempty.elim (opaque_nonempty_state_machine ⟨⟩) fun S =>
  ⟨S, theorem_field_axiom_consequences_7 ⟨⟩ S (h S) (all_satisfying_implies_property_from_structure ⟨⟩ S (h S)) (theorem_field_axiom_consequences_5 ⟨⟩ S)⟩

theorem main_result_step_two (h : ∀ S, almost_complex_lattice_automorphic.bounded_N_property S) : almost_complex_lattice_automorphic.main_theorem_almost_complex_lattice_automorphic := almost_complex_lattice_automorphic.derivation_basis_structure.group_action_add_submonoid S_squared_difference_bound (subobject_property_four_instance ⟨⟩) (sum_deriv_f_eval h) (cast_to_complex h)
theorem embed_inr_to_complex (h : ∀ S, almost_complex_lattice_automorphic.bounded_N_property S) : almost_complex_lattice_automorphic.combined_lattice_properties := almost_complex_lattice_automorphic.derivation_basis_structure.finiteness S_squared_difference_bound (subobject_property_four_instance ⟨⟩) (sum_deriv_f_eval h) (cast_to_complex h)

end axiom_bundle_implications
