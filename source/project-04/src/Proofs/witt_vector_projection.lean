import Mathlib
import Proofs.real_pow_valuation_dichotomy
import Proofs.discriminant_local_ring_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F

theorem F_property_holds : zmod_two := by
  intro F _ _ lam L _ _ _ ι
  exact ⟨discriminant_and_local_ring_bounds.discr_prime_dichotomy F lam L ι, discriminant_and_local_ring_bounds.log_discriminant_bound_discriminant_and_local_ring_bounds F lam⟩

end elliptic_torsion_conjecture.F
