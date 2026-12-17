import Proofs.irreducibility_framework
import Proofs.dvr_localization_characterization

set_option autoImplicit false
namespace ideal_saturation_main_theorems

theorem main_implication_ideal_saturation_main_theorems_2 : auxiliary_data_spectral_sl2_analytic → discrete_val_ring_membership := fun _ _ _ _ _ _ _ _ _ _ q h => dvr_localization_characterization.dvr_characterization_of_range q h

end ideal_saturation_main_theorems
