module
public import Proofs.weierstrass_valuation_bound_2
public import Proofs.weierstrass_discriminant

@[expose] public section

namespace valuation_height_bounds_3

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma integral_point_condition_holds_at_zero : integral_point_condition_valuation_height_bounds_5 val (0 : W.toAffine.Point) := Or.inl rfl

private lemma integral_point_condition_valuation_height_bounds_5.neg' (hW : minimal_weierstrass_equation val W) {T : W.toAffine.Point}
    (hT : integral_point_condition_valuation_height_bounds_5 val T) : integral_point_condition_valuation_height_bounds_5 val (-T) := by
  classical
  simpa using integral_point_condition_valuation_height_bounds_5.sub_2 hW integral_point_condition_holds_at_zero hT

open Classical in
private lemma integral_point_condition_valuation_height_bounds_5.add' (hW : minimal_weierstrass_equation val W) {S T : W.toAffine.Point}
    (hS : integral_point_condition_valuation_height_bounds_5 val S) (hT : integral_point_condition_valuation_height_bounds_5 val T) :
    integral_point_condition_valuation_height_bounds_5 val (S + T) := by
  simpa using integral_point_condition_valuation_height_bounds_5.sub_2 hW hS (integral_point_condition_valuation_height_bounds_5.neg' hW hT)

open Classical in
private lemma integral_point_condition_valuation_height_bounds_5.nat_smul_preserves_valuation (hW : minimal_weierstrass_equation val W) {T : W.toAffine.Point}
    (hT : integral_point_condition_valuation_height_bounds_5 val T) (n : ℕ) : integral_point_condition_valuation_height_bounds_5 val (n • T) := by
  induction n with
  | zero => simpa using (integral_point_condition_holds_at_zero : integral_point_condition_valuation_height_bounds_5 val (0 : W.toAffine.Point))
  | succ n ih => simpa [succ_nsmul] using integral_point_condition_valuation_height_bounds_5.add' hW ih hT

open Classical in
private lemma scalar_mult_valuation_transfer (hW : minimal_weierstrass_equation val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) {d : ZMod p} (hd : d ≠ 0) {a : Fin 2 → ZMod p}
    (h : integral_point_condition_valuation_height_bounds_5 val (e (d • a))) : integral_point_condition_valuation_height_bounds_5 val (e a) := by
  have hk := integral_point_condition_valuation_height_bounds_5.nat_smul_preserves_valuation hW h (d⁻¹).val
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, smul_smul,
    inv_mul_cancel₀ hd, one_smul] at hk
  exact hk
open Classical in
theorem valuation_all_nonzero_under_growth (hW : minimal_weierstrass_equation val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (he : Function.Injective e) (c : ZMod p)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (norm_inv_two_complex_le_one : c ≠ -1)
    (jacobian_eq : ∀ a, val ((e a).xRep 0) ≤ 1 → val ((e (c • a)).xRep 0 - (e a).xRep 0) < 1) :
    ∀ a, a ≠ 0 → integral_point_condition_valuation_height_bounds_5 val (e a) := by
  intro a ha
  by_contra hk
  have hk' := hk
  simp only [integral_point_condition_valuation_height_bounds_5, not_or, not_lt] at hk'
  obtain ⟨h_remainder_5, hx1⟩ := hk'
  have kernel_nonzero : ∀ b, b ≠ 0 → e b ≠ 0 := fun b hb h => hb (he (h.trans e.map_zero.symm))
  have hca : c • a ≠ 0 := smul_ne_zero hc0 ha
  have hx2 : val ((e (c • a)).xRep 0) ≤ 1 := by
    have h : (e (c • a)).xRep 0 = ((e (c • a)).xRep 0 - (e a).xRep 0) + (e a).xRep 0 := by ring
    rw [h]
    exact (Valuation.map_add _ _ _).trans (max_le (jacobian_eq a hx1).le hx1)
  have h_geom_decay_ne_zero : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have h_c_sq_bound_2 : c + 1 ≠ 0 := fun h => norm_inv_two_complex_le_one (eq_neg_of_add_eq_zero_left h)
  rcases addition_or_negation_near_identity hW (kernel_nonzero _ hca) h_remainder_5 hx2 hx1 (jacobian_eq a hx1) with h | h
  · rw [← map_add, ← one_smul (ZMod p) a, smul_smul, mul_one, ← add_smul] at h
    exact hk (scalar_mult_valuation_transfer hW e h_c_sq_bound_2 h)
  · rw [← map_sub, ← one_smul (ZMod p) a, smul_smul, mul_one, ← sub_smul] at h
    exact hk (scalar_mult_valuation_transfer hW e h_geom_decay_ne_zero h)

end valuation_height_bounds_3
