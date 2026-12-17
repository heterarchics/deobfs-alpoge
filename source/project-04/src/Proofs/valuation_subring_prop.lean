import Proofs.valuation_submodule_constructions
import Proofs.dvr_local_extension
set_option autoImplicit false

namespace transcendence_main_conjectures.dvr_derivation_integrality.C

theorem C_implies : transcendence_main_conjectures.C.valuation_subring_extension_to_rational_function := fun _ _ _ _ O φ => extend_local_hom_to_rational_functions O φ

end transcendence_main_conjectures.dvr_derivation_integrality.C
