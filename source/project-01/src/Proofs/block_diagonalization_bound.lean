import Proofs.torus_period_domain_axioms
import Proofs.orthogonal_complement_approximation

set_option autoImplicit false
namespace approximation_growth_bounds
open axiom_bundle_derivations

theorem projection_fixes_span : lie_algebra_slice_axioms_bundle :=
  ⟨derive_symplectic_action_axiom ⟨⟩, prop_7_2 ⟨⟩, prop_11_axiom_bundle_derivations ⟨⟩, prop_13_axiom_bundle_derivations ⟨⟩, prop_14_axiom_bundle_derivations ⟨⟩, integrality_implies_lie_condition_from_axioms ⟨⟩,
   bounded_lie_approximation_from_axiom_bundle ⟨⟩, analytic_closure_implies_arithmetic_group_properties ⟨⟩, axiom_bundle_derives_forall_g_exists_base ⟨⟩, field_prop_1_galois_characterization_from_axioms ⟨⟩, field_prop_2_threshold_at_least_one_from_axioms ⟨⟩, field_prop_3_main_conclusion_with_hypotheses_from_axioms ⟨⟩,
   main_implication_statement_from_axioms ⟨⟩, field_prop_4_dimension_equals_height_from_axioms ⟨⟩, height_submodule_existence_from_axioms ⟨⟩, prop_F_holds_axiom_bundle_derivations_3 ⟨⟩, prop_F_holds_axiom_bundle_derivations_4 ⟨⟩, prop_F_holds_axiom_bundle_derivations_8 ⟨⟩,
   prop_f1_implies_eventual_algebraicity ⟨⟩, countable_subfield_galois_property_axiom_bundle_derivations ⟨⟩, prop_12_adjoin_divisibility_from_axioms ⟨⟩, minimal_set_characterization_from_axioms ⟨⟩, analytic_cohomological_bound_from_axioms ⟨⟩, coefficient_vanishing_from_axioms ⟨⟩,
   theorem_a_axiom_bundle_derivations ⟨⟩, index_finset_sigma_from_axioms ⟨⟩⟩
theorem block_diagonalization_theorem : reduction_exists := extend_derivations_to_adjoin projection_fixes_span
theorem parametrization_bound_conjecture : separating_polynomial_property_bounded_degree_variety_conjectures := univ_case_consequence projection_fixes_span (axiom_bundle_derives_torus_shift_covering ⟨⟩) (derive_field_automorphism_compatibility ⟨⟩) (prop_2_2 ⟨⟩) (lie_bound_for_torus_from_axioms ⟨⟩)

end approximation_growth_bounds
