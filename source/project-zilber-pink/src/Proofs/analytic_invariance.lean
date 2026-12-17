import Proofs.eigenvalue_automorphic_congruence
import Proofs.polynomial_growth_translation
import Proofs.opaque_gram_invariance
import Proofs.delta_real_matrix_map
import Proofs.subalgebra_interpolation_bound
import Proofs.operator_norm_growth
import Proofs.analytic_separate_diff
import Proofs.trace_pairing_positivity
import Proofs.commutator_complex_structure
import Proofs.analytic_matrix_ops
import Proofs.relatively_compact_range
import Proofs.group_action_finite_index
import Proofs.adjoint_action_conjugacy
import Proofs.lie_ideal_real_span

set_option autoImplicit false
namespace automorphic_forms_lie_algebra.transcendental_integrability
open axiom_bundle_derivations

theorem differentiable_implies_analytic_opaque : differentiable_implies_analytic_good_uniformization_hypotheses := analyticity_from_differentiability.differentiable_implies_analytic_opaque (axiom_bundle_derives_period_domain_axiom ⟨⟩) (prop_8_axiom_bundle_derivations ⟨⟩) (prop_10_axiom_bundle_derivations ⟨⟩) (prop_13_axiom_bundle_derivations ⟨⟩)
theorem analytic_implies_invariance_instance : automorphic_form_invariance_equiv := operator_norm_growth_bounds.analytic_implies_invariance_instance differentiable_implies_analytic_opaque
theorem zero_set_cardinality_bound_smoothness_algebra : trivial_group_automorphic_bound_automorphic_forms_lie_algebra := translate_preserves_growth.rational_vector_in_submodule (axiom_bundle_derives_period_domain_axiom ⟨⟩) (derive_symplectic_action_axiom ⟨⟩) (prop_F_holds_axiom_bundle_derivations_10 ⟨⟩) (prop_F_holds_axiom_bundle_derivations_11 ⟨⟩) analytic_implies_invariance_instance
  (delta_to_real_matrix_properties.implies_delta_to_real_matrix_properties automorphic_forms.transcendental_integrability.exp_action_on_X automorphic_forms.transcendental_integrability.multiplicative_action_instance analytic_implies_invariance_instance) subalgebra_interpolation_bound.proper_subgroup_existence
theorem special_mu_set : hodge_locus_property := trace_pairing_positivity.cartan_element_in_center (axiom_bundle_derives_period_domain_axiom ⟨⟩) (prop_6_2 ⟨⟩) (prop_11_axiom_bundle_derivations ⟨⟩) (prop_13_axiom_bundle_derivations ⟨⟩) (lie_algebra_chart_existence_holds ⟨⟩)
theorem surj_onto_image : local_trivialization_exists := commutator_triple_identities.surj_onto_image (axiom_bundle_derives_period_domain_axiom ⟨⟩) (prop_6_2 ⟨⟩)

theorem main_theorem_statement_alias : main_subgroup_property :=
  gram_matrix_invariance.opaque_main_theorem_implication_gram_matrix_invariance (axiom_bundle_derives_period_domain_axiom ⟨⟩) differentiable_implies_analytic_opaque zero_set_cardinality_bound_smoothness_algebra (B.ext_galois_basis (axiom_bundle_derives_period_domain_axiom ⟨⟩) (prop_6_2 ⟨⟩)) special_mu_set surj_onto_image (complex_structure_analytic_matrices.lifted_char_poly_eval special_mu_set surj_onto_image) (compact_range_matrix_bounds.nonunit_iff_valuation_lt_one (axiom_bundle_derives_period_domain_axiom ⟨⟩) special_mu_set)
    (U.main_result_group_action_finite_index (axiom_bundle_derives_period_domain_axiom ⟨⟩) (derive_symplectic_action_axiom ⟨⟩) (prop_6_2 ⟨⟩) (axiom_bundle_derives_torus_shift_covering ⟨⟩) (root_counting_bound_from_axiom_bundle ⟨⟩) (span_surjectivity_from_axiom_bundle_axiom_bundle_derivations ⟨⟩) special_mu_set)
    (adjoint_action_conjugacy.main_result_adjoint_action_conjugacy (axiom_bundle_derives_period_domain_axiom ⟨⟩) (derive_symplectic_action_axiom ⟨⟩) (prop_5_2 ⟨⟩) special_mu_set surj_onto_image)
    (lie_ideal_membership.opaque_main_conclusion (axiom_bundle_derives_period_domain_axiom ⟨⟩) (prop_5_2 ⟨⟩) (prop_6_2 ⟨⟩) (prop_13_axiom_bundle_derivations ⟨⟩) special_mu_set)

end automorphic_forms_lie_algebra.transcendental_integrability
