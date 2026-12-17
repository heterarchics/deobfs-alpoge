import Proofs.group_property_bounds
import Proofs.algebraic_independence_heights

set_option autoImplicit false

namespace good_triples_height.J
open matrix_quadratic_form_bounds period_domain_axioms

theorem finite_type_embedding_into_complex : K.algebraic_independence_extension_algebraic_independence_heights_2 := fun _ _ _ h_mu_property _ _ hτ h0 =>
  (approximation_growth_bounds.Q.gen (axiom_bundle_derivations.prop_13_axiom_bundle_derivations ⟨⟩) (axiom_bundle_derivations.analytic_closure_implies_arithmetic_group_properties ⟨⟩) (axiom_bundle_derivations.prop_F_holds_axiom_bundle_derivations_3 ⟨⟩) (axiom_bundle_derivations.prop_12_adjoin_divisibility_from_axioms ⟨⟩)
    (axiom_bundle_derivations.prop_8 ⟨⟩) (axiom_bundle_derivations.index_finset_sigma_from_axioms ⟨⟩) h_mu_property.compatible_structure_canonical_family h_mu_property.p_adic_main_theorem hτ h0).imp
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem finite_ideal_generator_completeness_group_representation_bounds : finite_ideal_generator_completeness_good_triples_height :=
  K.finite_ideal_generator_completeness_group_representation_bounds good_triples_structure_bound approximation_growth_bounds.def_complement_element.cut finite_type_embedding_into_complex (galois_descent_criterion_axiom_bundle_derivations ⟨⟩) (prop_b_holds_period_domain_axioms ⟨⟩) (transcendence_rank_equality_and_separation_from_struct ⟨⟩) (transcendence_rank_axioms_from_structure ⟨⟩) (galois_equivariance_from_structure ⟨⟩)
    (theta_transformation_product_from_structure ⟨⟩)

end good_triples_height.J
