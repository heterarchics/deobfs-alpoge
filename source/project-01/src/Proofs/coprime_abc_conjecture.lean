module
public import Proofs.faltings_height_weierstrass

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds Real

private lemma real_pow_sixth_root_identity_valuation_height_bounds_5_2 {x : ℝ} (hx : 0 ≤ x) (e : ℝ) :
    (x ^ (e / 6)) ^ 6 = x ^ e := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

private lemma real_pow_expansion_identity {A r : ℝ} (ε : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) :
    ((8 * A) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε) * r ^ (1 + ε)) ^ 6 =
      8 * A * (4 * r) ^ (6 + 6 * ε) := by
  have z_sub_x_ne_zero : ((8 * A) ^ (1 / 6 : ℝ)) ^ 6 = 8 * A := by
    rw [real_pow_sixth_root_identity_valuation_height_bounds_5_2 (by positivity) 1, Real.rpow_one]
  have h4 : ((4 : ℝ) ^ (1 + ε)) ^ 6 = 4 ^ (6 + 6 * ε) := by
    rw [show 1 + ε = (6 + 6 * ε) / 6 by ring, real_pow_sixth_root_identity_valuation_height_bounds_5_2 (by norm_num)]
  have pow_expand : (r ^ (1 + ε)) ^ 6 = r ^ (6 + 6 * ε) := by
    rw [show 1 + ε = (6 + 6 * ε) / 6 by ring, real_pow_sixth_root_identity_valuation_height_bounds_5_2 hr]
  rw [mul_pow, mul_pow, z_sub_x_ne_zero, h4, pow_expand, Real.mul_rpow (by norm_num) hr]
  ring

theorem coprime_implies_abc_conjecture : conjecture_coprime_implies_result := by
  intro h_coprime_weierstrass h_intro_115 ε hε
  obtain ⟨C, hC⟩ := h_intro_115 (6 * ε) (by positivity)
  refine ⟨(8 * |C|) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε), ?_⟩
  intro a b c ha hb hab habc
  obtain ⟨W, hΔ, exists_orthogonal_nilpotent_element, hc₄, hN⟩ := h_coprime_weierstrass a b c ha hb hab habc
  have hS := hC W hΔ exists_orthogonal_nilpotent_element
  have hr : (0 : ℝ) ≤ (radical_diophantine_approximation_height_bounds (a * b * c) : ℝ) := Nat.cast_nonneg _
  have hc : (c : ℝ) ^ 6 ≤ 8 * |(W.c₄ : ℝ)| ^ 3 := by
    have h2 : (c : ℝ) ^ 2 ≤ 2 * |(W.c₄ : ℝ)| := by exact_mod_cast hc₄
    calc (c : ℝ) ^ 6 = ((c : ℝ) ^ 2) ^ 3 := by ring
      _ ≤ (2 * |(W.c₄ : ℝ)|) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
      _ = 8 * |(W.c₄ : ℝ)| ^ 3 := by ring
  have h_cubic_coeff_bound : |(W.c₄ : ℝ)| ^ 3 ≤ C * (curve_radical_bound W : ℝ) ^ (6 + 6 * ε) := by
    refine le_trans ?_ hS
    have hmax : |W.c₄| ^ 3 ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    exact_mod_cast hmax
  have hN' : (curve_radical_bound W : ℝ) ≤ 4 * (radical_diophantine_approximation_height_bounds (a * b * c) : ℝ) := by exact_mod_cast hN
  have h_c0_le_n : C * (curve_radical_bound W : ℝ) ^ (6 + 6 * ε) ≤
      |C| * (4 * (radical_diophantine_approximation_height_bounds (a * b * c) : ℝ)) ^ (6 + 6 * ε) :=
    calc C * (curve_radical_bound W : ℝ) ^ (6 + 6 * ε)
        ≤ |C| * (curve_radical_bound W : ℝ) ^ (6 + 6 * ε) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (4 * (radical_diophantine_approximation_height_bounds (a * b * c) : ℝ)) ^ (6 + 6 * ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hN' (by positivity)) (abs_nonneg C)
  have reduction_coordinate_height_dichotomy : (c : ℝ) ^ 6 ≤
      ((8 * |C|) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε) * (radical_diophantine_approximation_height_bounds (a * b * c) : ℝ) ^ (1 + ε)) ^ 6 := by
    rw [real_pow_expansion_identity ε (abs_nonneg C) hr]
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 reduction_coordinate_height_dichotomy

end valuation_height_bounds_3

