import Proofs.definable_valuation_fields
import Proofs.integral_element_transfer
set_option autoImplicit false

namespace derivation_frame_existence
theorem intermediate_field_algebraic_decomposition_assertion : intermediate_field_algebraic_decomposition := fun _ _ _ _ _ _ _ _ _ _ _ _ => intermediate_field_integral_transfer.join_adjoin_refinement
end derivation_frame_existence
