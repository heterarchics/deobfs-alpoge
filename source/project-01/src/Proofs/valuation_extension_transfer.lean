import Proofs.jacobian_valuation_model
import Proofs.etale_lifting_jacobian

set_option autoImplicit false
namespace derivation_frame_existence

theorem comm_square_over_spec : Lift := fun k R ι _ _ _ _ _ _ _ _ _ P u x₀ h => etale_lifting.from_avg k R ι P u x₀ h

end derivation_frame_existence
