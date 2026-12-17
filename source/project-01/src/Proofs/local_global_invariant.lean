import Proofs.spectral_sl2_triple
import Proofs.idempotent_ring_identities
set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem theorem_composition : existence_idempotent_extension := fun _ _ _ _ _ _ _ _ O P θ θ' => rational_or_closure_prop.from_avg O P θ θ'
end ideal_saturation_main_theorems.spectral_sl2_analytic
