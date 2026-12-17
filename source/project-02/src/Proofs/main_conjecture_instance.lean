import Proofs.diophantine_approx_definable
import Proofs.opaque_state_bundle
namespace bounded_height_framework.algebraic_independence_bounding

theorem main_conjecture_5_instance : main_conjecture_5_implication := fun T C =>
  { proj := diophantine_approximation_definability.proj_satisfies T
    restrict_theta_to_j := (diophantine_approximation_definability.satisfies_diophantine_approximation_definability_2 T).1
    pos := diophantine_approximation_definability.diophantine_approximation_arithmetically_definable T
    neg := diophantine_approximation_definability.combined_proj_and_satisfies T
    h_arith_definable := diophantine_approximation_definability.opaque_master_hypothesis_bundle_application T C }

end bounded_height_framework.algebraic_independence_bounding
