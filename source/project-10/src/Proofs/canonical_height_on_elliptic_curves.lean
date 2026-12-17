module
public import Proofs.derivative_height_conjectures

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real Filter Topology

section Abstract

variable {G : Type*} [AddCommGroup G]

private lemma quadratic_approximation_double_bound (h : G → ℝ) (C : ℝ)
    (hC : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C) (h0 : h 0 = 0) (P : G) :
    |h (2 • P) - 4 * h P| ≤ C := by
  have key := hC P P
  rw [sub_self, h0, ← two_smul ℕ P] at key
  have e : h (2 • P) - 4 * h P = h (2 • P) + 0 - 2 * (h P + h P) := by ring
  rwa [e]

private lemma consecutive_terms_decay (h : G → ℝ) (C : ℝ)
    (hC : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C) (h0 : h 0 = 0) (P : G)
    (m : ℕ) : dist (h ((2 ^ m) • P) / 4 ^ m) (h ((2 ^ (m + 1)) • P) / 4 ^ (m + 1)) ≤
      C / 4 * (1 / 4) ^ m := by
  have key := quadratic_approximation_double_bound h C hC h0 ((2 ^ m) • P)
  rw [← mul_smul, ← pow_succ'] at key
  rw [dist_comm, Real.dist_eq]
  have e : h ((2 ^ (m + 1)) • P) / 4 ^ (m + 1) - h ((2 ^ m) • P) / 4 ^ m
      = (h ((2 ^ (m + 1)) • P) - 4 * h ((2 ^ m) • P)) * ((1 / 4) ^ m / 4) := by
    rw [pow_succ, one_div_pow]; field_simp; ring
  rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < (1 / 4) ^ m / 4 by positivity)]
  calc |h ((2 ^ (m + 1)) • P) - 4 * h ((2 ^ m) • P)| * ((1 / 4) ^ m / 4)
      ≤ C * ((1 / 4) ^ m / 4) := mul_le_mul_of_nonneg_right key (by positivity)
    _ = C / 4 * (1 / 4) ^ m := by ring

private lemma sequence_converges (h : G → ℝ) (C : ℝ)
    (hC : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C) (h0 : h 0 = 0) (P : G) :
    Tendsto (fun m : ℕ => h ((2 ^ m) • P) / 4 ^ m) atTop
      (𝓝 (limUnder atTop fun m : ℕ => h ((2 ^ m) • P) / 4 ^ m)) := by
  have hc : CauchySeq (fun m : ℕ => h ((2 ^ m) • P) / 4 ^ m) :=
    cauchySeq_of_le_geometric (1 / 4) (C / 4) (by norm_num) (consecutive_terms_decay h C hC h0 P)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

end Abstract

private lemma weierstrass_curve_is_elliptic_valuation_height_bounds_5 {W : WeierstrassCurve ℚ} (hW : W.Δ ≠ 0) :
    W.toAffine.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr hW⟩

private lemma zero_point_naive_height_is_zero (W : WeierstrassCurve ℚ) :
    (0 : W.toAffine.Point).naiveHeight = 0 := by
  simp [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁,
    WeierstrassCurve.Affine.Point.xRep_zero]

private lemma naive_height_of_affine_point (W : WeierstrassCurve ℚ) (x y : ℚ)
    (h : W.toAffine.Nonsingular x y) :
    (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point).naiveHeight =
      log (max |(x.num : ℝ)| x.den) := by
  rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁]
  simp only [WeierstrassCurve.Affine.Point.xRep, Matrix.cons_val_zero]
  rw [Rat.logHeight₁_eq_log_max, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]

theorem canonical_height_properties_main_theorem : canonical_height_properties := by
  intro W hW
  have := weierstrass_curve_is_elliptic_valuation_height_bounds_5 hW
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  refine ⟨?_, fun P => ?_, fun x y h => naive_height_of_affine_point W x y h⟩
  · have := WeierstrassCurve.Affine.finite_torsion (W := W.toAffine)
    exact Nat.card_pos
  · exact sequence_converges _ C hC (zero_point_naive_height_is_zero W) P

end valuation_height_bounds_4
