module
public import Proofs.theta_series_j_invariant
public import Proofs.elliptic_lattice_scaling
public import Proofs.frame_determinant

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem steedman_sgn_character_multiplicativity (f : Frame W p L) (hj : j_invariant_variant W ≠ 0) (hj' : j_invariant_variant W ≠ 1728) (hp : 1000 ≤ p)
    (s t : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ f.S (s * t) a = ε • (f.S s ((t : L →+* L).comp a) * f.S t a) := by
  have hcomp : ((s * t : L ≃ₐ[ℚ] L) : L →+* L).comp a = (s : L →+* L).comp ((t : L →+* L).comp a) :=
    RingHom.ext fun x => rfl
  obtain ⟨hj0, hj1⟩ := j_invariant_nonzero_not_1728 f hj hj' ((s : L →+* L).comp ((t : L →+* L).comp a))
  have det_bound_divisibility : (f.S s ((t : L →+* L).comp a) * f.S t a).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (frame_det_nonzero f _ _) (frame_det_nonzero f _ _)
  refine matrix_theta_equality_implies_scalar_multiple (by omega) hj0 hj1 (frame_det_nonzero f _ _) det_bound_divisibility fun v _ => ?_
  have h1 := f.galois_action_on_frame_coordinates (s * t) a 0 v
  rw [AlgEquiv.mul_apply, f.galois_action_on_frame_coordinates t a 0 v, f.galois_action_on_frame_coordinates s _ 0, Matrix.mulVec_mulVec, hcomp] at h1
  have h2 := congrArg f.ι h1
  rw [f.eq_scaled_weierstrass, f.eq_scaled_weierstrass] at h2
  exact h2.symm

end valuation_height_bounds_4.entropy_structure
