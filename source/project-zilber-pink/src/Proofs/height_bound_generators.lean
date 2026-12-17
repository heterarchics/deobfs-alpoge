import Proofs.group_property_bounds
import Proofs.number_field_height_bound

set_option autoImplicit false

namespace good_triples_height.J
open matrix_quadratic_form_bounds period_domain_axioms

theorem hb (e : finite_ideal_generator_completeness_good_triples_height) : bounded_approximation_lie_algebra :=
  matrix_entry_bound_diophantine_approximation_bounds_7.number_field_height_bound_main (derive_symplectic_action_axiom ⟨⟩) (derive_sym_action_and_group_cocycle ⟨⟩) (group_action_analytic_cocycle_from_axioms ⟨⟩) (analytic_closure_implies_domain_analytic_action ⟨⟩) (lie_algebra_local_bound_prop1 ⟨⟩) (lie_algebra_local_bound_prop2 ⟨⟩)
    (symplectic_embedding_axioms_instance ⟨⟩) (orbit_decomposition_axioms_hold ⟨⟩) (prop_b_holds_period_domain_axioms ⟨⟩) (theta_transformation_product_from_structure ⟨⟩) (base_implies_main_from_structure ⟨⟩) (main_height_axiom_from_structure ⟨⟩)
    good_triples_structure_bound G_property_7.good e h_satisfies_property_at_20 iterated_triple_composition_bound action_preserves_membership

end good_triples_height.J
