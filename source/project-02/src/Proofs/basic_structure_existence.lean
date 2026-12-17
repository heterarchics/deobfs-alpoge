import Proofs.slope_field_instance
import Proofs.valuation_ring_conjunction_bundle
import Proofs.jacobian_chart_bundle
import Proofs.opaque_hypothesis_bundle
import Proofs.field_extension_valuation_structure

namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2

theorem basic_structure_holds : basic_structure :=
  have s := Field.seq_elem
  have c := integral_covering_and_lifting.coefficient_bundle.canonical_chain
  have p := s.main_hypotheses_bundle s.closure
  ⟨main_hypothesis_bundle_assembled, c, p, s.has_neg_order_element s.closure p, s.cardinality_delta_norm_bounds c s.closure p (s.has_neg_order_element s.closure p),
    s.dimension s.closure s.regular,
    s.expansion c s.closure p s.regular main_hypothesis_bundle_assembled.surjective_cover (s.parameter s.closure s.regular main_hypothesis_bundle_assembled.surjective_cover),
    Field.herbrand_dimension_formula_2.seq_elem.top c s.closure p⟩

end bounded_height_framework.smooth_proper_integral_curve
