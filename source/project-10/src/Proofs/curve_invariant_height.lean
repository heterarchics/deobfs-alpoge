module
public import Proofs.faltings_height_weierstrass

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

private lemma c4_c6_max_formula (W : WeierstrassCurve ℤ) :
    curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  simp [curve_invariant_max_norm, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast,
    sq_abs]

private lemma discriminant_bound_by_c4_c6_valuation_height_bounds_5_2 (W : WeierstrassCurve ℤ) :
    1728 * |(W.Δ : ℝ)| ≤ 2 * max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have h1 : 1728 * |(W.Δ : ℝ)| ≤ |(W.c₄ : ℝ)| ^ 3 + (W.c₆ : ℝ) ^ 2 := by
    calc 1728 * |(W.Δ : ℝ)| = |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
          rw [← hrel, abs_mul]; norm_num
      _ ≤ |(W.c₄ : ℝ) ^ 3| + |(W.c₆ : ℝ) ^ 2| := abs_sub _ _
      _ = |(W.c₄ : ℝ)| ^ 3 + (W.c₆ : ℝ) ^ 2 := by rw [abs_pow, abs_pow, sq_abs]
  have h2 := le_max_left (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2)
  have h3 := le_max_right (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2)
  linarith

private lemma height_bound_by_log_invariant (hA : archimedean_height_power_inequality) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hs : 0 < curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) :
    integral_height_integer_curve W ≤ (1 / 12) * log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) := by
  set V := W.map (Int.castRingHom ℂ)
  have h_discriminant_ne_zero : V.Δ ≠ 0 := by simpa [V, WeierstrassCurve.map_Δ] using hΔ
  have ideal_restriction_norm_bound := hA V h_discriminant_ne_zero
  have hpos : 0 < curve_invariant_max_norm V ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hs _
  have nonvanishing_log_representation := log_le_log hpos ideal_restriction_norm_bound
  rw [log_rpow hs] at nonvanishing_log_representation
  unfold integral_height_integer_curve
  linarith

theorem main_conditional_result_valuation_height_bounds_5 : conjecture_conditional_result := by
  intro hA hG ε K hε hε' hK hN W hΔ exists_orthogonal_nilpotent_element
  have hS := hG ε K hε hε' hK hN W hΔ exists_orthogonal_nilpotent_element
  set s := curve_invariant_max_norm (W.map (Int.castRingHom ℂ))
  have hsize : s = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := c4_c6_max_formula W
  have h_delta_abs_pos : 0 < |(W.Δ : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ)
  have hs : 0 < s := by
    have := discriminant_bound_by_c4_c6_valuation_height_bounds_5_2 W
    rw [← hsize] at this
    linarith
  have hM :
      s ≤ 6 ^ 12 * (K * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
    refine le_trans ?_ hS
    rw [hsize]
    push_cast
    exact le_max_left _ _
  have h5 : 0 < 1 - 5 * ε := by linarith
  have valuation_bound_submodule_2 : 0 < (curve_radical_bound W : ℝ) := by
    rcases (Nat.cast_nonneg (curve_radical_bound W) : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero, zero_rpow (by linarith), mul_zero,
        zero_rpow (div_pos (by norm_num) h5).ne', mul_zero] at hM
      linarith
  have h_radical_pos : 0 < 36 * (curve_radical_bound W : ℝ) := by positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε) := mul_pos hK0 (rpow_pos_of_pos h_radical_pos _)
  have nonvanishing_log_representation := log_le_log hs hM
  rw [log_mul (by positivity) (rpow_pos_of_pos hX _).ne', log_rpow hX, log_mul hK0.ne'
    (rpow_pos_of_pos h_radical_pos _).ne', log_rpow h_radical_pos, log_pow] at nonvanishing_log_representation
  have hh := height_bound_by_log_invariant hA W hΔ hs
  have key : (1 / 12 : ℝ) * (↑(12 : ℕ) * log 6 + 6 / (1 - 5 * ε) *
      (log K + (1 + ε) * log (36 * (curve_radical_bound W : ℝ)))) =
      log 6 + (log K + (1 + ε) * log (36 * (curve_radical_bound W : ℝ))) / (2 * (1 - 5 * ε)) := by
    field_simp
    push_cast
    ring
  linarith [key]

end valuation_height_bounds_4
