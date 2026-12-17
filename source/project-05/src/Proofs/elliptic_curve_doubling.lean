module
public import Proofs.elliptic_curve_height_2

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

private lemma elliptic_curve_reduction_identity (A B : ℤ) (x : ℚ) :
    (12 * x ^ 2 + 16 * A) * duplication_map A B ![x, 1] 0 -
      (3 * x ^ 3 - 5 * A * x - 27 * B) * duplication_map A B ![x, 1] 1 =
        4 * (elliptic_curve_discriminant A B : ℚ) := by
  simp only [duplication_map, elliptic_curve_discriminant, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma nonvanishing_derivative_at_root_valuation_height_bounds_5 (A B : ℤ) (hD : elliptic_curve_discriminant A B ≠ 0) (x : ℚ)
    (hV : duplication_map A B ![x, 1] 1 = 0) : duplication_map A B ![x, 1] 0 ≠ 0 := by
  intro hU
  have h := elliptic_curve_reduction_identity A B x
  rw [hU, hV] at h
  have : (elliptic_curve_discriminant A B : ℚ) ≠ 0 := by exact_mod_cast hD
  apply this
  linarith

private lemma derivative_evaluation_formula_valuation_height_bounds_5 (A B : ℤ) (x : ℚ) :
    duplication_map A B ![x, 1] 1 = 4 * (x ^ 3 + A * x + B) := by
  simp [duplication_map]

private lemma eval_quartic_polynomial_identity (A B : ℤ) (x : ℚ) :
    duplication_map A B ![x, 1] 0 = x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2 := by
  simp [duplication_map]

private lemma affine_weierstrass_equation {A B : ℤ} {x y : ℚ}
    (h : (weierstrass_curve_from_int A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simp only [weierstrass_curve_from_int] at h1
  linear_combination h1

theorem doubling_proportional_to_map_main : doubling_proportional_to_map := by
  intro A B hD P
  classical
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    change (2 • (0 : elliptic_curve_points_type A B)).xRep = (1 : ℚ) • duplication_map A B (0 : elliptic_curve_points_type A B).xRep
    rw [smul_zero, Affine.Point.xRep_zero]
    ext i
    fin_cases i <;> simp [duplication_map]
  · rw [two_nsmul, Affine.Point.xRep_some]
    have hy := affine_weierstrass_equation h
    by_cases hn : y = (weierstrass_curve_from_int A B).toAffine.negY x y
    · have hy0 : y = 0 := by
        simp only [Affine.negY, weierstrass_curve_from_int] at hn
        linarith
      have hV : duplication_map A B ![x, 1] 1 = 0 := by
        rw [derivative_evaluation_formula_valuation_height_bounds_5, ← hy, hy0]
        ring
      have hU := nonvanishing_derivative_at_root_valuation_height_bounds_5 A B hD x hV
      refine ⟨(duplication_map A B ![x, 1] 0)⁻¹, inv_ne_zero hU, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_eq h hn]
      ext i
      fin_cases i
      · simp [hU]
      · simp [hV]
    · have hy0 : y ≠ 0 := by
        intro hy0
        apply hn
        simp [Affine.negY, weierstrass_curve_from_int, hy0]
      have hV : duplication_map A B ![x, 1] 1 ≠ 0 := by
        rw [derivative_evaluation_formula_valuation_height_bounds_5, ← hy]
        exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hy0)
      refine ⟨(duplication_map A B ![x, 1] 1)⁻¹, inv_ne_zero hV, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_ne h hn]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        rw [eval_quartic_polynomial_identity, derivative_evaluation_formula_valuation_height_bounds_5]
        rw [eq_comm, inv_mul_eq_div]
        congr 1 <;> simp only [weierstrass_curve_from_int, b₂, b₄, b₆, b₈] <;> ring
      · simp [hV]

end valuation_height_bounds_4
