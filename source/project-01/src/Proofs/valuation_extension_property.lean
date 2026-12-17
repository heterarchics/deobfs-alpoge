import Proofs.definable_valuation_fields
import Proofs.galois_valuation_approximation
set_option autoImplicit false

namespace derivation_frame_existence
theorem valuation_extension_property_holds_derivation_frame_existence : valuation_extension_property_derivation_frame_existence := fun K _ _ _ _ _ _ _ _ _ _ _ h_valuation_subring_6 σ₀ h => good_pair_condition_algebraic_independence_heights_3.lift K h_valuation_subring_6 σ₀ h
end derivation_frame_existence
