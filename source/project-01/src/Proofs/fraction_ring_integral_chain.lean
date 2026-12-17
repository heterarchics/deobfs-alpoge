import Proofs.wronskian_valuation_bound
import Proofs.valuation_subring_integrality_3
set_option autoImplicit false

namespace ideal_saturation_main_theorems.K
theorem valuation_chain_implies_fraction_ring_integral : k_data_bundle_structure → derivation_extension_lattice_reduction → valuation_extension_compatibility → exterior_power_derivations := fun o _ _ => non_integer_endomorphism_implies_property.index_type_constructor o fun _ _ _ _ _ _ _ _ h => B.valuation_subring_integrality_5.fin h
end ideal_saturation_main_theorems.K
