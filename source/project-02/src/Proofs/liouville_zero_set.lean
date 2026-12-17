import Proofs.closed_set_vanishing
import Proofs.closed_set_containment

namespace abelian_variety_computability

theorem main_result_180 : liouville_zero_set_property := fun _ _ _ c =>
  ⟨fun q m hq => liouville_zero_set_property.existence_of_closed_set_for_vanishing c q m hq, fun _ _ hY morphism_evaluation_at_points h => liouville_zero_set_property.closed_set_containment_via_points hY morphism_evaluation_at_points h⟩

end abelian_variety_computability
