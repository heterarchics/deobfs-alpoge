import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.derivation_extension_norms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.G

open MvPolynomial

def degree_and_height_bound_def : Prop :=
  ∀ (j : ℕ) (i : Fin 5),
    ((⇑(elliptic_torsion_conjecture.D ℤ))^[j] (X i)).totalDegree ≤ 1 + 2 * j ∧
      mv_polynomial_l1_norm_height_bounds_and_derivations ((⇑(elliptic_torsion_conjecture.D ℤ))^[j] (X i)) ≤ (100 * (j + 1)) ^ j

end elliptic_torsion_conjecture.G
