import Proofs.irreducibility_framework
import Proofs.integral_closure_derivations

set_option autoImplicit false

theorem ideal_saturation_main_theorems.main_implication_chain_3 : ideal_saturation_main_theorems.auxiliary_data_spectral_sl2_analytic → ideal_saturation_main_theorems.irreducibility_data → ideal_saturation_main_theorems.noetherian_property_ideal_saturation_main_theorems → ideal_saturation_main_theorems.derivation_preserves_integral :=
  fun _ _ fn k L _ _ _ _ B _ fg => ideal_saturation_main_theorems.integral_closure_and_derivations.derivation_preserves_integrality B fg (fn k L B fg)
