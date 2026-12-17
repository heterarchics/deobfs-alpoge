module
public import Proofs.xi_valuation_bound

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem frame_valuation_bound_j_invariant_torsion (f : Frame W p L)
    (w : HeightOneSpectrum (𝓞 L)) (hw : valuation_log_at w (6 * p : L) = 0) (s : L ≃ₐ[ℚ] L) (a : F →+* L)
    (h_nilpotent : 0 ≤ valuation_log_at w (a (j_invariant_variant W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (k : Fin 3) {v : Fin 2 → ZMod p}
    (fatou_component : v ≠ 0) :
    w.valuation L (f.ξ ((s : L →+* L).comp a) k (f.S s a *ᵥ v) - f.ξ a k v) < 1 := by
  have h := hs _ (xi_valuation_bound f w hw a h_nilpotent k fatou_component)
  rwa [f.galois_action_on_frame_coordinates] at h

end valuation_height_bounds_4.entropy_structure
