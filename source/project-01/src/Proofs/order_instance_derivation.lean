import Proofs.homogeneous_ideal_properties
import Proofs.prime_ideal_properties

set_option autoImplicit false

theorem ideal_saturation_main_theorems.W.derivation_determinant_valuation : ideal_saturation_main_theorems.auxiliary_data_spectral_sl2_analytic → derivation_frame_existence.primcodable_structure.closure_under_arithmetic → ideal_saturation_main_theorems.W.Order := fun o _ _ _ _ _ _ _ _ _ O _ _ m s => ideal_theory_prime_homogeneous.index_type_constructor o.sat O m rfl (s.integral _ _)
