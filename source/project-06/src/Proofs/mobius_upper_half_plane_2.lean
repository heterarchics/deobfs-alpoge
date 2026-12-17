module
public import Proofs.mobius_transform_bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private lemma real_part_zero : rho_point.re = 0 := by simp [rho_point, UpperHalfPlane.re]

private lemma imaginary_part_three_halves : rho_point.im = 3 / 2 := by simp [rho_point, UpperHalfPlane.im]

private lemma sl2_int_determinant_eq_one (γ : SL(2, ℤ)) :
    (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

private lemma denominator_positivity_upper_half_plane (γ : SL(2, ℤ)) : 0 < 4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2 := by
  have det_bound_divisibility := sl2_int_determinant_eq_one γ
  by_contra h
  have hc : (γ 1 0 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 1 : ℝ), sq_nonneg (γ 1 0 : ℝ)]
  have hd : (γ 1 1 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 1 : ℝ), sq_nonneg (γ 1 0 : ℝ)]
  rw [hc, hd] at det_bound_divisibility
  simp at det_bound_divisibility

private lemma mobius_action_at_three_half_i (γ : SL(2, ℤ)) :
    ((γ • rho_point : ℍ) : ℂ) =
      ((γ 0 0 : ℝ) * (3 / 2 * I) + (γ 0 1 : ℝ)) / ((γ 1 0 : ℝ) * (3 / 2 * I) + (γ 1 1 : ℝ)) := by
  rw [coe_specialLinearGroup_apply]
  simp [rho_point]

private lemma mobius_real_part_formula (γ : SL(2, ℤ)) :
    (γ • rho_point).re =
      (9 * (γ 0 0 : ℝ) * γ 1 0 + 4 * γ 0 1 * γ 1 1)
          / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2) := by
  have hN := denominator_positivity_upper_half_plane γ
  rw [UpperHalfPlane.re, mobius_action_at_three_half_i, Complex.div_re]
  simp [Complex.normSq_apply]
  field_simp
  ring

private lemma mobius_imaginary_part_formula_upper_half_plane_3 (γ : SL(2, ℤ)) :
    (γ • rho_point).im = 6 / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2) := by
  have hN := denominator_positivity_upper_half_plane γ
  have det_bound_divisibility := sl2_int_determinant_eq_one γ
  rw [UpperHalfPlane.im, mobius_action_at_three_half_i, Complex.div_im]
  simp [Complex.normSq_apply]
  field_simp
  linear_combination (6 / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2)) * det_bound_divisibility

theorem cosh_dist_formula (γ : SL(2, ℤ)) :
    Real.cosh (dist rho_point (γ • rho_point)) =
      ((γ 0 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2
          + 4 * (γ 0 1 : ℝ) ^ 2 / 9 + 9 * (γ 1 0 : ℝ) ^ 2 / 4) / 2 := by
  have hN := denominator_positivity_upper_half_plane γ
  have det_bound_divisibility := sl2_int_determinant_eq_one γ
  rw [cosh_dist', mobius_real_part_formula, mobius_imaginary_part_formula_upper_half_plane_3, real_part_zero, imaginary_part_three_halves]
  field_simp
  linear_combination (-5184 * ((γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 + 1)) * det_bound_divisibility

private lemma cosh_dist_integer_scaling (γ : SL(2, ℤ)) :
    72 * Real.cosh (dist rho_point (γ • rho_point)) =
      ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) := by
  rw [cosh_dist_formula]
  push_cast
  ring

private lemma int_square_lt_one_implies_zero {n : ℤ} (h : n ^ 2 < 1) : n = 0 :=
  Int.abs_lt_one_iff.mp ((sq_lt_one_iff_abs_lt_one n).mp h)

private lemma small_norm_implies_identity (γ : SL(2, ℤ))
    (h : 36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 < 88)
        : γ = 1 ∨ γ = -1 := by
  have det_bound_divisibility : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h' := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at h'
  have hc : γ 1 0 = 0 := by
    by_contra hc
    have h1 : 1 ≤ γ 1 0 ^ 2 := by
      have := sq_pos_of_ne_zero hc
      omega
    have ha : γ 0 0 = 0 := int_square_lt_one_implies_zero
        (by nlinarith [sq_nonneg (γ 1 1), sq_nonneg (γ 0 1)])
    have hb : γ 0 1 = 0 := int_square_lt_one_implies_zero
        (by nlinarith [sq_nonneg (γ 1 1), sq_nonneg (γ 0 0)])
    rw [ha, hb] at det_bound_divisibility
    simp at det_bound_divisibility
  rw [hc, mul_zero, sub_zero] at det_bound_divisibility
  have hb : γ 0 1 = 0 := by
    apply int_square_lt_one_implies_zero
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' det_bound_divisibility with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
    · rw [ha, hd, hc] at h
      nlinarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' det_bound_divisibility with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

theorem stabilizer_of_three_half_i (γ : SL(2, ℤ)) :
    γ • rho_point = rho_point ↔ γ = 1 ∨ γ = -1 := by
  constructor
  · intro h
    apply small_norm_implies_identity
    have h_ineq_72 := cosh_dist_integer_scaling γ
    rw [h, dist_self, Real.cosh_zero] at h_ineq_72
    have : ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) < 88 := by
      rw [← h_ineq_72]; norm_num
    exact_mod_cast this
  · rintro (rfl | rfl) <;> simp

private lemma cosh_two_fifths_lt_nine_eighths : Real.cosh (2 / 5) < 9 / 8 := by
  calc Real.cosh (2 / 5) ≤ Real.exp ((2 / 5) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
    _ < 1 / (1 - (2 / 5) ^ 2 / 2) :=
        Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
    _ < 9 / 8 := by norm_num

theorem min_distance_lower_bound {γ : SL(2, ℤ)} (hγ : γ • rho_point ≠ rho_point) :
    2 / 5 ≤ dist rho_point (γ • rho_point) := by
  by_contra hlt
  push Not at hlt
  apply hγ
  rw [stabilizer_of_three_half_i]
  apply small_norm_implies_identity
  have log_cosh_bound : Real.cosh (dist rho_point (γ • rho_point)) < Real.cosh (2 / 5) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    exact hlt
  have h_ineq_72 := cosh_dist_integer_scaling γ
  have : ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) < 88 := by
    rw [← h_ineq_72]; linarith [cosh_two_fifths_lt_nine_eighths]
  exact_mod_cast this

theorem distance_upper_bound_by_entry_bound {γ : SL(2, ℤ)} {T : ℝ} (hT : 1 ≤ T)
    (hγ : ∀ i j, |(γ i j : ℝ)| ≤ T) :
        dist rho_point (γ • rho_point) ≤ 2 * Real.log T + 2 := by
  have hsq : ∀ i j, (γ i j : ℝ) ^ 2 ≤ T ^ 2 := fun i j => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hγ i j) 2
  set d := dist rho_point (γ • rho_point)
  have log_cosh_bound : Real.cosh d ≤ 169 * T ^ 2 / 72 := by
    rw [cosh_dist_formula]
    linarith [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1]
  have exp_nilpotent_intertiner : Real.exp d ≤ 2 * Real.cosh d := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-d)]
  have he : 25 / 4 ≤ Real.exp 2 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (zero_le_one' ℝ)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith
  have valuation_subring_integral_2 : 0 < T := by linarith
  have hrhs : Real.exp (2 * Real.log T + 2) = T ^ 2 * Real.exp 2 := by
    rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log valuation_subring_integral_2]
    ring
  rw [← Real.exp_le_exp, hrhs]
  nlinarith [sq_nonneg T]

end UpperHalfPlane
