import Proofs.valuation_wronskian_bound_2
import Proofs.valuation_integral_derivation
set_option autoImplicit false

namespace derivation_approximation_framework.wronskian_derivation_frames

theorem inv_sq : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework := fun _ _ _ _ _ _ O θ χ δ h hδ a upper_half_digit ha => derivation_approximation_framework.valuation_integral_element_derivation.rank_bound_induction O θ χ δ h.1 h.2.1 h.2.2.1 h.2.2.2 hδ a upper_half_digit ha

end derivation_approximation_framework.wronskian_derivation_frames
