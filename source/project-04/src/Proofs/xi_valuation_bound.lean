module
public import Proofs.det_over_linear_form
public import Proofs.j_invariant_sl2z

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem xi_valuation_bound (f : Frame W p L) (w : HeightOneSpectrum (𝓞 L))
    (hw : valuation_log_at w (6 * p : L) = 0) (a : F →+* L) (h_nilpotent : 0 ≤ valuation_log_at w (a (j_invariant_variant W))) (k : Fin 3)
    {v : Fin 2 → ZMod p} (fatou_component : v ≠ 0) : w.valuation L (f.ξ a k v) ≤ 1 := by
  have hj : w.valuation L (a (j_invariant_variant W)) ≤ 1 := by
    unfold valuation_log_at at h_nilpotent
    by_cases h0 : w.valuation L (a (j_invariant_variant W)) = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at h_nilpotent
      exact h_nilpotent
  exact xi_elements_have_bounded_valuation f.root hw (f.invariant a) hj (f.eq_scaled_weierstrass a) k fatou_component

end valuation_height_bounds_4.entropy_structure
