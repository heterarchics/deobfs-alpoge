import Proofs.irreducibility_framework
import Proofs.jacobian_det_bounds
import Proofs.polynomial_ae_nonvanishing

set_option autoImplicit false

theorem ideal_saturation_main_theorems.ring_data_implies_zero_set_measure_zero : ideal_saturation_main_theorems.auxiliary_data_spectral_sl2_analytic → ideal_saturation_main_theorems.multivariate_ideal_membership := fun _ _ _ _ u Δ h => by
  simp only [ideal_saturation_main_theorems.jacobian_determinant_measure_bounds.matrix_det_equals_operator_det]
  exact ideal_saturation_main_theorems.almost_everywhere_nonvanishing.null u Δ h
