import Proofs.effective_nullstellensatz_induction
import Proofs.prime_ideal_membership
set_option autoImplicit false

namespace ideal_saturation_main_theorems.F
theorem base_hypotheses_imply_prime_ideal_restriction : base_hypotheses_structure → prime_ideal_restriction_property := fun _ _ _ _ _ _ _ _ => bilinear_trace_bound.from_avg
end ideal_saturation_main_theorems.F
