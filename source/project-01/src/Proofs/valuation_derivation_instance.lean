import Proofs.valuation_wronskian_bound_2
import Proofs.valuation_subring_existence
set_option autoImplicit false

namespace derivation_approximation_framework.wronskian_derivation_frames

theorem map_div_2 : derivation_approximation_framework.valuation_bound_under_galois := fun _ _ _ _ _ _ _ _ _ _ _ A _ hz fg ha a0 hi => derivation_approximation_framework.valuation_subring_existence.from_avg A hz fg ha a0 hi

end derivation_approximation_framework.wronskian_derivation_frames
