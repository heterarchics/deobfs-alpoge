module
public import Proofs.weierstrass_sequence_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

private lemma condition_monotone_in_K_valuation_height_bounds_5 {ε K K' : ℝ} (h : abc_inequality ε K) (hK : K ≤ K') : abc_inequality ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma weierstrass_discriminant_positive (W : WeierstrassCurve ℤ) : 0 < (curve_radical_bound W : ℝ) := by
  unfold curve_radical_bound discriminant_radical_bound_valuation_height_bounds_5
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma log_six_lt_two_valuation_height_bounds_5 : log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

private lemma rational_expression_identity_valuation_height_bounds_5 (m : ℕ) (k L : ℝ) :
    (k + (1 + 1 / (3 * (m : ℝ) + 8)) * (log 36 + L)) / (2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8)))) =
      (3 * m + 8) / (6 * m + 6) * k + (1 / 2 + 1 / ((m : ℝ) + 1)) * (log 36 + L) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have z_sub_x_ne_zero : (3 * (m : ℝ) + 8) ≠ 0 := by positivity
  have reduction_coordinate_height_dichotomy : (6 * (m : ℝ) + 6) ≠ 0 := by positivity
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hden : 2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8))) = (6 * m + 6) / (3 * m + 8) := by
    field_simp
    ring
  rw [hden]
  field_simp
  ring

theorem single_hypothesis_implies_conclusion : single_hypothesis_implies_conclusion_prop := by
  intro h_extra_32 K hK m W hΔ exists_orthogonal_nilpotent_element
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : ((linear_formula_3m7 m : ℕ) : ℝ) + 1 = 3 * m + 8 := by
    simp only [linear_formula_3m7]
    push_cast
    ring
  set K' : ℝ := max ((K (linear_formula_3m7 m) : ℕ) : ℝ) 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have logHeight_nat_bound : abc_inequality (1 / (3 * (m : ℝ) + 8)) K' := by
    rw [← hn]
    exact condition_monotone_in_K_valuation_height_bounds_5 (hK (linear_formula_3m7 m)) (le_max_left _ _)
  have hε0 : 0 < 1 / (3 * (m : ℝ) + 8) := by positivity
  have h_frac_lt_five : 1 / (3 * (m : ℝ) + 8) < 1 / 5 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h := h_extra_32 _ K' hε0 h_frac_lt_five hK1 logHeight_nat_bound W hΔ exists_orthogonal_nilpotent_element
  have hN := weierstrass_discriminant_positive W
  rw [Real.log_mul (by norm_num) hN.ne', rational_expression_identity_valuation_height_bounds_5] at h
  have hC : ((linear_bound_K K m : ℕ) : ℝ) = 2 * K' + 8 := by
    simp only [linear_bound_K, hK']
    push_cast
    ring
  rw [hC]
  have h_minkowski_approx := log_six_lt_two_valuation_height_bounds_5
  have h_radical_pos : log 36 = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h_log_six_pos : 0 < log 6 := Real.log_pos (by norm_num)
  have transition_matrix_existence : 0 ≤ log K' := Real.log_nonneg hK1
  have h_log_le_sub_one_2 : log K' ≤ K' - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have ha0 : 0 ≤ (3 * (m : ℝ) + 8) / (6 * m + 6) := by positivity
  have ha : (3 * (m : ℝ) + 8) / (6 * m + 6) ≤ 4 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h_delta_nonneg : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hδ : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hak : (3 * (m : ℝ) + 8) / (6 * m + 6) * log K' ≤ 4 / 3 * log K' :=
    mul_le_mul_of_nonneg_right ha transition_matrix_existence
  have h_log_coeff_bound_2 : (1 / 2 + 1 / ((m : ℝ) + 1)) * log 36 ≤ 3 / 2 * log 36 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [h_radical_pos]; linarith)
  nlinarith
