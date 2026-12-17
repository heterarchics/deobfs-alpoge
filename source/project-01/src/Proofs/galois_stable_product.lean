import Proofs.jacobian_valuation_model
import Proofs.derivation_adjoin_extension
set_option autoImplicit false

namespace derivation_frame_existence
theorem galois_stable_product_condition_holds : filter_structure_shift_lift_convexity := fun _ _ _ _ _ _ _ T δ => etale_subring_valuation.from_avg T δ
end derivation_frame_existence
