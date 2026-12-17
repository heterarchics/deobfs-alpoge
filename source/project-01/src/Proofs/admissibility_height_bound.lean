module
public import Proofs.structural_property_hypotheses
public import Proofs.height_bound_norm_decomp
public import Proofs.height_discriminant_bound

@[expose] public section

namespace bounded_height_framework_2.distance_completeness
open height_bound_norm_decomposition

theorem main_implication_b_holds : height_bound_norm_decomposition := fun _ hW hU hS =>
  ⟨fun h =>
    ⟨structural_property_under_hypotheses hW hU hS h, opaque_implication_chain_height_bound_norm_decomposition hW hU hS h⟩,
    implies_height_bound_with_log_discriminant⟩

end bounded_height_framework_2.distance_completeness
