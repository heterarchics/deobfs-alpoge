import Proofs.group_property_bounds
import Proofs.approximation_degree_bounds

set_option autoImplicit false

namespace good_triples_height.J
open matrix_quadratic_form_bounds period_domain_axioms

theorem global_result_from_h0 : main_conjunction_of_hypotheses_good_triples_height := P.implies_from_lie_module_parameters
  ⟨composite_prop_bundle_1_holds ⟨⟩, span_of_characteristic_functions_holds_for_structured_element ⟨⟩, transcendence_rank_axioms_from_structure ⟨⟩, base_implies_main_from_structure ⟨⟩, transcendence_rank_stratification_from_struct ⟨⟩, main_height_axiom_from_structure ⟨⟩, good_triples_structure_bound, g_satisfies_property_9.alg,
    fun g M l r 𝔮 𝔟 h_lie_subalgebra theta_series_sub a a' s h1 h2 h3 => (g_satisfies_property_9.pair g M l r 𝔮 𝔟 h_lie_subalgebra theta_series_sub a a' s h1 h2 h3).1⟩

end good_triples_height.J
