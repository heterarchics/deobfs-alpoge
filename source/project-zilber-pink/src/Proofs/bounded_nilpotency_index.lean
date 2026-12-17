import Proofs.group_property_bounds
import Proofs.nilpotency_diophantine_approximation

set_option autoImplicit false

namespace good_triples_height.J
open matrix_quadratic_form_bounds period_domain_axioms

theorem main_nilpotency_result : pointwise_degree_bound :=
  L.main_nilpotency_result (composite_prop_bundle_1_holds ⟨⟩) (span_of_characteristic_functions_holds_for_structured_element ⟨⟩) (composite_bundle_4_from_struct ⟨⟩) (ext_field_of_complex_span_from_structure ⟨⟩) (main_height_axiom_from_structure ⟨⟩) good_triples_structure_bound galois_bounded_degree_bound_instance

end good_triples_height.J
