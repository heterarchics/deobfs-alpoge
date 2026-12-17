import Proofs.spectral_sl2_triple
import Proofs.nilpotent_sl2_weight_zero

set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem alias_main_result : no_intermediate_weight := fun _ _ _ _ _ _ _ _ s c w => index_type_option.index_type_constructor s.commutator_eq_h s.hΛ s.nil c w

end ideal_saturation_main_theorems.spectral_sl2_analytic
