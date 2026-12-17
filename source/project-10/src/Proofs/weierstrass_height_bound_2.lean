module
public import Proofs.l_function_height_bounds_2
public import Proofs.abc_inequality_variant
public import Proofs.height_function_bounds
public import Proofs.weierstrass_discriminant_bound
public import Proofs.discriminant_radical_factorization

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

private theorem implies_from_valuation_height_bounds_5_10 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : abc_inequality ε K) : curve_coefficient_bound_via_hall ε K :=
  height_main_theorem_valuation_height_bounds_5 ε K hε hε' hK weierstrass_bounded_sixth_power_divisor
    (abc_conjecture_implies_hall_with_radical ε K hε hε' hK (main_abc_result ε K h))

private theorem weierstrass_discriminant_formula_valuation_height_bounds_5_3 (W : WeierstrassCurve ℤ) :
    curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  simp only [curve_invariant_max_norm, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem weierstrass_discriminant_upper_bound {ε K : ℝ} (hG : curve_coefficient_bound_via_hall ε K)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (exists_orthogonal_nilpotent_element : minimal_discriminant W) :
    curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ≤
      6 ^ 12 * (K * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  refine le_trans ?_ (hG W hΔ exists_orthogonal_nilpotent_element)
  rw [weierstrass_discriminant_formula_valuation_height_bounds_5_3]
  push_cast
  exact le_max_left _ _

private theorem real_power_identity_twelfth_root {ε X : ℝ} (hε' : ε < 1 / 5) (hX : 0 ≤ X) :
    ((6 : ℝ) ^ 12 * X ^ (6 / (1 - 5 * ε))) ^ (1 / 12 : ℝ) =
      6 * X ^ (1 / (2 * (1 - 5 * ε))) := by
  have kernel_nonzero : (1 - 5 * ε) ≠ 0 := by linarith
  rw [mul_rpow (by positivity) (rpow_nonneg hX _), ← rpow_mul hX, ← rpow_natCast,
    ← rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  congr 1
  · norm_num
  · congr 1
    field_simp
    ring

theorem main_result_height_power_bound : height_power_bound_valuation_height_bounds_5 := by
  intro ε K hε hε' hK logHeight_nat_bound W hΔ exists_orthogonal_nilpotent_element
  have hS := weierstrass_discriminant_upper_bound (implies_from_valuation_height_bounds_5_10 hε hε' hK logHeight_nat_bound) W hΔ exists_orthogonal_nilpotent_element
  have hX : 0 ≤ K * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have hS0 : 0 ≤ curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) := by
    rw [weierstrass_discriminant_formula_valuation_height_bounds_5_3]
    positivity
  calc curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ)
      ≤ (6 ^ 12 * (K * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))) ^
          (1 / 12 : ℝ) := rpow_le_rpow hS0 hS (by norm_num)
    _ = height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) := by
      rw [real_power_identity_twelfth_root hε' hX, height_bound_expression_valuation_height_bounds_5]

end valuation_height_bounds_4
