module
public import Proofs.iterate_height_bound_convergence
public import Proofs.fast_growing_iterate_bounds
public import Proofs.height_bound_lift_frames

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

theorem iterate_reaches_property_eight_proof : iterate_reaches_system_height_bound_at_8 := fun G hG _ G' hG' =>
  constructible_set_conclusion_bundle.implication_chain_step_3_instance G G' (level_relation.lift (i := 7) ⟨hG, hG'⟩)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
