import Proofs.weighted_approximation_bounds_3
import Proofs.hessian_directional_bound
set_option autoImplicit false

namespace ideal_saturation_main_theorems

theorem abc_conjecture_implies_local_max_bound : full_assumptions_bundle_extended → second_order_local_max_bound := fun _ _ _ _ _ v _ hψ m ⟨_, _, a, e, H⟩ => hessian_local_max_bound.indicator_is_good hψ m v a e H

end ideal_saturation_main_theorems
