import Proofs.irreducibility_framework
import Proofs.jacobian_det_bounds

set_option autoImplicit false

theorem ideal_saturation_main_theorems.implies_to_3 : ideal_saturation_main_theorems.auxiliary_data_spectral_sl2_analytic → ideal_saturation_main_theorems.holomorphic_polynomial_eval := fun _ _ _ _ D u V m h hm => ideal_saturation_main_theorems.jacobian_determinant_measure_bounds.change_of_variables_partition D u V m h hm
