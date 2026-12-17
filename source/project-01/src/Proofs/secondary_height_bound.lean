import Proofs.bounded_integral_coefficients
import Proofs.integral_extension_lift
set_option autoImplicit false

namespace derivation_frame_existence
theorem secondary_height_lower_bound_derivation_frame_existence : ultraproduct_transfer_framework := fun K L ι κ _ _ _ _ _ _ _ _ x T top => gl_valuation_lift.number_field_specialization_bound K L ι κ x T top
end derivation_frame_existence
