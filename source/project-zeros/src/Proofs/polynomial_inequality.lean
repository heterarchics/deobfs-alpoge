module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.polynomial_inequality_for_large_parameters_2

theorem polynomial_inequality_for_large_parameters {a G r ρ : ℝ} (ha : 10 ^ 5 ≤ a) (hG : a ^ 1000 ≤ G) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hra : r + ρ ≤ a) :
    a ^ 10 * G + 20 * (r + ρ + 1) * a * (1 + Real.log (a / (2 * a ^ 10 * G)⁻¹)) + r + 1 ≤ 2 * a ^ 10 * G := by
  have imaginary_part_inequality : 1 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := by linarith
  have house_pow_le_pow_house : a ≤ a ^ 1000 := le_self_pow₀ imaginary_part_inequality (by norm_num)
  have wronskian_valuation_bounds_2 : 1 ≤ G := le_trans (le_trans imaginary_part_inequality house_pow_le_pow_house) hG
  have h_min_spec : 0 < G := by linarith
  have h_pow_le_pow_48 : (0 : ℝ) < a ^ 20 := by positivity
  have nonvanishing_log_representation : Real.log (a / (2 * a ^ 10 * G)⁻¹) = Real.log 2 + 11 * Real.log a + Real.log G := by
    rw [div_inv_eq_mul]
    have e : a * (2 * a ^ 10 * G) = 2 * a ^ 11 * G := by ring
    rw [e, Real.log_mul (by positivity) h_min_spec.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have linear_le_tower : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hla : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith)
  have h_la_ne_zero : 0 ≤ Real.log a := Real.log_nonneg imaginary_part_inequality
  have rat_smul_apply : Real.log G ≤ G / a ^ 20 + 20 * a := by
    have e : Real.log G = Real.log (G / a ^ 20) + 20 * Real.log a := by
      rw [Real.log_div h_min_spec.ne' h_pow_le_pow_48.ne', Real.log_pow]
      push_cast
      ring
    have h1 := Real.log_le_sub_one_of_pos (div_pos h_min_spec h_pow_le_pow_48)
    rw [e]
    linarith
  have h_log_g_nonneg : 0 ≤ Real.log G := Real.log_nonneg wronskian_valuation_bounds_2
  set L := 1 + Real.log (a / (2 * a ^ 10 * G)⁻¹) with hL
  have l_pos : 0 ≤ L := by
    rw [hL, nonvanishing_log_representation]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have h_good_structure_bound : L ≤ 2 + 31 * a + G / a ^ 20 := by
    rw [hL, nonvanishing_log_representation]
    linarith
  have hK : 20 * (r + ρ + 1) * a ≤ 40 * a ^ 2 := by nlinarith
  have s1 : 20 * (r + ρ + 1) * a * L ≤ 40 * a ^ 2 * L := mul_le_mul_of_nonneg_right hK l_pos
  have s2 : 40 * a ^ 2 * L ≤ 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) :=
    mul_le_mul_of_nonneg_left h_good_structure_bound (by positivity)
  have main_theorem_chain_2_main_implication_chains : 40 * a ^ 2 * (G / a ^ 20) ≤ G := by
    have e : 40 * a ^ 2 * (G / a ^ 20) = (40 / a ^ 18) * G := by
      field_simp
    rw [e]
    have one_le_pow_eighteen : 40 ≤ a ^ 18 := le_trans (by linarith) (le_self_pow₀ imaginary_part_inequality (by norm_num))
    have hq : 40 / a ^ 18 ≤ 1 := (div_le_one (by positivity)).2 one_le_pow_eighteen
    exact mul_le_of_le_one_left h_min_spec.le hq
  have main_theorem_chain_3_main_implication_chains : 40 * a ^ 2 * (2 + 31 * a) + a + 1 ≤ a ^ 4 := by
    have h3 : 0 ≤ a ^ 3 := by positivity
    have bounded_rational_projection_from_linear_map : a ^ 4 = a * a ^ 3 := by ring
    have analytic_equiv_property_implication : a ≤ a ^ 3 := le_self_pow₀ imaginary_part_inequality (by norm_num)
    have main_implication_one_holds_number_theoretic_transfer : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ imaginary_part_inequality (by norm_num)
    have h_cubic_inequality : 1322 * a ^ 3 ≤ a * a ^ 3 := mul_le_mul_of_nonneg_right (by linarith) h3
    nlinarith
  have hypotheses_implication_chain : a ^ 4 ≤ G := le_trans (pow_le_pow_right₀ imaginary_part_inequality (by norm_num)) hG
  have e6_weight_finset : 2 * G ≤ a ^ 10 * G := by
    have : (2 : ℝ) ≤ a ^ 10 := le_trans (by linarith) (le_self_pow₀ imaginary_part_inequality (by norm_num))
    exact mul_le_mul_of_nonneg_right this h_min_spec.le
  have e2 : 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) = 40 * a ^ 2 * (2 + 31 * a) + 40 * a ^ 2 * (G / a ^ 20) := by
    ring
  linarith

end spectral_character_approximation.sieve_equidistribution.polynomial_inequality_for_large_parameters_2
