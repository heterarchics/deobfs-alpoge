import Mathlib
import Proofs.frame_invariants_nonzero
import Proofs.galois_conjugation_frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F

theorem field_property_holds_elliptic_curve_torsion_height_bounds : elliptic_torsion_conjecture.F.frame_coefficients_in_module :=
  elliptic_torsion_conjecture.F.galois_conjugation_frame_maps.frame_map_is_linear (fun K _ _ W _ fr => (elliptic_torsion_conjecture.C.frame_nonsingular_additive_bijective_torsion_valuation_bounds_3 K W fr).2.1)

end elliptic_torsion_conjecture.F
