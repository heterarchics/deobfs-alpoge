import Proofs.group_property_bounds
import Proofs.lie_algebra_bounded_decomposition
import Proofs.diophantine_approx_bound
import Proofs.lie_algebra_trace_bounds

set_option autoImplicit false

namespace good_triples_height.J
open matrix_quadratic_form_bounds period_domain_axioms

theorem fiber_set_bounded_dependence_structure : lie_subalgebra_decomposition_existence :=
  theta_series_lie_algebra.pade_approximation_main.main_result_bounded_integer_lifts_and_rational_submodules_3 (axiom_bundle_derives_period_domain_axiom ⟨⟩) (derive_symplectic_action_axiom ⟨⟩) (prop_6_2 ⟨⟩) (prop_7_2 ⟨⟩) (prop_15_axiom_bundle_derivations ⟨⟩) (prop_16_axiom_bundle_derivations ⟨⟩) (gaussian_sum_period_domain.T.sum_deriv_f_eval
    (axiom_bundle_derives_period_domain_axiom ⟨⟩) (prop_5_2 ⟨⟩) (prop_7_2 ⟨⟩) (prop_8_axiom_bundle_derivations ⟨⟩) (prop_9_2 ⟨⟩) (prop_10_axiom_bundle_derivations ⟨⟩) (prop_11_axiom_bundle_derivations ⟨⟩))
    (seminorm_axioms_instance ⟨⟩) (symplectic_embedding_axioms_instance ⟨⟩) (orbit_decomposition_axioms_hold ⟨⟩) (prop_a_holds_period_domain_axioms ⟨⟩) (prop_b_holds_period_domain_axioms ⟨⟩) (prop_c_holds_period_domain_axioms ⟨⟩) (prop_d_holds ⟨⟩)
    (prop_h_holds_period_domain_axioms ⟨⟩) (theta_series_lie_algebra.derivation_eval_structure.rational_approximation_bound_bounded_integer_lifts_and_rational_submodules) (good_triples_structure_bound) (theta_series_lie_algebra.C.main_result_with_opaque_parameters (composite_prop_bundle_1_holds ⟨⟩) (span_of_characteristic_functions_holds_for_structured_element ⟨⟩) (theta_transformation_product_from_structure ⟨⟩) (base_implies_main_from_structure ⟨⟩)
    (transcendence_rank_equality_and_separation_from_struct ⟨⟩))

end good_triples_height.J
