import Proofs.homogeneous_ideal_properties
import Proofs.integral_closure_jacobian

set_option autoImplicit false

namespace ideal_saturation_main_theorems.W

theorem implication_chain_ideal_theory_main_3 : auxiliary_data_spectral_sl2_analytic → derivation_frame_existence.primcodable_structure.closure_under_arithmetic → alg_hom_smoothness := by
  intro _ _ N c D K L _ _ _ _ O ξ κ I t x χ hI hom forall_measurable int chi_zero_eq_y h_independence_3 h_sep_3 sep
  exact matrix_determinant_diophantine_approximation.last_active_index N c D K L O ξ κ I t _ IsLocalRing.residue_surjective x (Set.image_eq_range ξ _) χ hI hom forall_measurable int chi_zero_eq_y h_independence_3 h_sep_3 sep

end ideal_saturation_main_theorems.W
