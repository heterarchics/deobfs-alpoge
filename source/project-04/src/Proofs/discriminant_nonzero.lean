module
public import Proofs.weierstrass_eisenstein_invariants
public import Proofs.weierstrass_p_discriminant

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

theorem discriminant_nonzero_valuation_height_bounds_5_2 (hF : weierstrass_p_surjectivity_and_fiber_structure) (τ : ℍ) : discriminant_j_invariant τ ≠ 0 := by
  have h : discriminant_j_invariant τ = weierstrass_discriminant_valuation_height_bounds_5 (period_pair_from_tau τ) := by
    simp only [discriminant_j_invariant, eisenstein_g2_scaled, eisenstein_g3_scaled, weierstrass_discriminant_valuation_height_bounds_5]
    ring
  rw [h]
  exact (discriminant_zeros_main_result hF (period_pair_from_tau τ)).1

end valuation_height_bounds_4
