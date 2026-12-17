import Proofs.irreducibility_framework
import Proofs.bounded_valuation_extension

set_option autoImplicit false
namespace ideal_saturation_main_theorems
theorem valuation_ideal_quotient_finite : auxiliary_data_spectral_sl2_analytic → valuation_transfer_main := fun _ _ _ _ _ _ _ _ S T H => valuation_adjoin_bounds.from_avg S T H
end ideal_saturation_main_theorems
