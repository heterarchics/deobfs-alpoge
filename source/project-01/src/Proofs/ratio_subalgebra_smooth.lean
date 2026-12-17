import Proofs.irreducibility_framework
import Proofs.smooth_algebra_derivations
set_option autoImplicit false

namespace ideal_saturation_main_theorems
theorem valuation_ring_local_properties : auxiliary_data_spectral_sl2_analytic → ratio_subalgebra_smooth := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hG sum_is_type_fn g integral_root_selector => smooth_algebra_derivations.fin2_decompose sum_is_type_fn hG integral_root_selector g.2
end ideal_saturation_main_theorems
