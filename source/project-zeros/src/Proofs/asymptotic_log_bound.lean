module

public import Mathlib

@[expose] public section

noncomputable section

namespace spectral_character_approximation.asymptotic_log_growth

theorem lambda_at_least_100 (E centralizer_extension : ℝ) (K₀ : ℕ) : ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    (x + 1) * (2 * Real.log K₀ + Real.log 2 + E * Real.log x) + 3 * centralizer_extension * Real.log x ≤ x ^ 2 ∧
      x + 1 ≤ x * Real.log x ^ 2 := by
  have h_ratio_bound_6 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  set c := |2 * Real.log K₀ + Real.log 2| with h_c_def_4
  set e := |E| with euler_eval_def
  set b := |centralizer_extension| with b_def_3
  have hc : 0 ≤ c := abs_nonneg _
  have he : 0 ≤ e := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have ha : 2 * Real.log K₀ + Real.log 2 ≤ c := le_abs_self _
  have hE : E ≤ e := le_abs_self _
  have hB : centralizer_extension ≤ b := le_abs_self _
  refine ⟨max (Real.exp 2) ((2 * c + 4 * e + 6 * b + 1) ^ 2), le_trans h_ratio_bound_6 (le_max_left _ _), ?_⟩
  intro x hx
  have e2_intertwining : Real.exp 2 ≤ x := le_trans (le_max_left _ _) hx
  have hM2 : (2 * c + 4 * e + 6 * b + 1) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) e2_intertwining
  have h_log_two_nonneg : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) e2_intertwining
    rwa [Real.log_exp] at this
  have nonvanishing_log_representation : Real.log x ≤ 2 * Real.sqrt x := by
    have h := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  generalize Real.sqrt x = s at nonvanishing_log_representation hss hs0
  generalize Real.log x = l at nonvanishing_log_representation h_log_two_nonneg ⊢
  subst hss
  have hM : 2 * c + 4 * e + 6 * b + 1 ≤ s := by
    nlinarith [hM2, hs0, hc, he, hb]
  have hs1 : 1 ≤ s := by linarith
  have h_s_le_s1 : 1 ≤ s * s := by nlinarith
  have h_last_bound_3 : 0 ≤ l := by linarith
  have h1 : 2 * Real.log K₀ + Real.log 2 + E * l ≤ c + e * (2 * s) := by
    have h1b : E * l ≤ e * l := mul_le_mul_of_nonneg_right hE h_last_bound_3
    have cover_refinement : e * l ≤ e * (2 * s) := mul_le_mul_of_nonneg_left nonvanishing_log_representation he
    linarith
  have h2 : centralizer_extension * l ≤ b * (2 * s) := by
    have h2b : centralizer_extension * l ≤ b * l := mul_le_mul_of_nonneg_right hB h_last_bound_3
    have c_lt_two_pow : b * l ≤ b * (2 * s) := mul_le_mul_of_nonneg_left nonvanishing_log_representation hb
    linarith
  have hpos : 0 ≤ c + e * (2 * s) := add_nonneg hc (mul_nonneg he (by linarith))
  have h3 : (s * s + 1) * (2 * Real.log K₀ + Real.log 2 + E * l) ≤
      (s * s + 1) * (c + e * (2 * s)) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have hA : (s * s + 1) * (c + e * (2 * s)) ≤ 2 * (s * s) * (c + e * (2 * s)) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos
  have hB' : 2 * (s * s) * (c + e * (2 * s)) + 3 * (b * (2 * s)) ≤
      s * s * s * (2 * c + 4 * e + 6 * b) := by
    nlinarith [mul_nonneg (mul_nonneg hc (mul_nonneg hs0 hs0)) (sub_nonneg.2 hs1),
      mul_nonneg (mul_nonneg hb hs0) (sub_nonneg.2 h_s_le_s1)]
  have hC : s * s * s * (2 * c + 4 * e + 6 * b) ≤ s * s * s * s :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg hs0 hs0) hs0)
  constructor
  · nlinarith [h2, h3, hA, hB', hC]
  · have log_4_le_3 : 4 ≤ l ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left log_4_le_3 (mul_nonneg hs0 hs0)]

end spectral_character_approximation.asymptotic_log_growth
