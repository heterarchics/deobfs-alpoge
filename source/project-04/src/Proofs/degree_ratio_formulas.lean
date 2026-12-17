import Mathlib
import Proofs.weierstrass_function_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_operator_degree_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds

theorem ratio_formula_degree_23 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    A.sq_2 ℓ * scaled_degree_bound_weierstrass_period_bounds ℓ / A.x0_2 ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.sq_2, A.x0_2, scaled_degree_bound_weierstrass_period_bounds, power_fourteen]
  push_cast
  field_simp
  ring

theorem doubled_ratio_formula_degree_23 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    2 * A.sq_2 ℓ * scaled_degree_bound_weierstrass_period_bounds ℓ / A.x0_2 ℓ = 4 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.sq_2, A.x0_2, scaled_degree_bound_weierstrass_period_bounds, power_fourteen]
  push_cast
  field_simp
  ring

theorem tripled_ratio_formula_degree_23 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    3 * A.sq_2 ℓ * scaled_degree_bound_weierstrass_period_bounds ℓ / A.x0_2 ℓ = 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.sq_2, A.x0_2, scaled_degree_bound_weierstrass_period_bounds, power_fourteen]
  push_cast
  field_simp
  ring

theorem product_formula_degree_30 (ℓ : ℕ) : A.sq_2 ℓ * scaled_degree_bound_weierstrass_period_bounds ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := by
  simp only [A.sq_2, scaled_degree_bound_weierstrass_period_bounds, power_fourteen]
  push_cast
  ring

end elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_operator_degree_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_operator_degree_bounds

theorem property_holds_for_A_weierstrass_period_bounds_2 : elliptic_torsion_conjecture.weierstrass_period_bounds.A.odd_integer_existence_in_interval := by
  intro ℓ hℓ
  have h1 : 1 ≤ ℓ := by omega
  refine ⟨2 * (2 * 10 ^ 5 * ℓ ^ 23) + 1, ⟨2 * 10 ^ 5 * ℓ ^ 23, rfl⟩, ?_, ?_⟩
  · rw [doubled_ratio_formula_degree_23 ℓ h1]
    push_cast
    linarith
  · rw [tripled_ratio_formula_degree_23 ℓ h1]
    push_cast
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by exact_mod_cast h1)
    nlinarith

theorem property_holds_for_A_weierstrass_period_bounds_3 : elliptic_torsion_conjecture.weierstrass_period_bounds.A.final_power_inequality := by
  intro ℓ n1 hℓ hn1
  have h1 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have l_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  rw [tripled_ratio_formula_degree_23 ℓ h1] at hn1
  set q : ℝ := A.sq_2 ℓ * scaled_degree_bound_weierstrass_period_bounds ℓ with hq
  have h_approx_2 : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := product_formula_degree_30 ℓ
  have integral_valued_implies_bounded_denominator : 6 ≤ q := by
    rw [h_approx_2]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hbase : 4 * A.exp_half_product ℓ / A.sqrt_expression_nr ℓ = Real.exp (Real.log 4 + 7 / 2 * q) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), A.exp_half_product, A.sqrt_expression_nr, mul_div_assoc, ← Real.exp_sub]
    congr 2
    rw [hq]
    ring
  rw [hbase, ← Real.exp_nat_mul]
  have h2 : (2 : ℝ) ^ (scaled_degree_bound_weierstrass_period_bounds ℓ * power_fourteen ℓ ^ 4) = Real.exp ((scaled_degree_bound_weierstrass_period_bounds ℓ * power_fourteen ℓ ^ 4 : ℕ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2, Real.exp_lt_exp]
  have h_log_four : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have h_log_two_nonneg := Real.log_two_gt_d9
  have hT : ((scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [scaled_degree_bound_weierstrass_period_bounds, power_fourteen]
    push_cast
    ring
  have hD : ((power_fourteen ℓ : ℕ) : ℝ) ^ 4 = (ℓ : ℝ) ^ 56 := by
    simp only [power_fourteen]
    push_cast
    ring
  push_cast
  rw [hT, hD]
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hA : Real.log 4 + 7 / 2 * q ≤ 4 * q := by linarith
  have h_poly_coeff_nonneg : 0 ≤ Real.log 4 + 7 / 2 * q := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  set L := (ℓ : ℝ) with hessian_def
  have h_l_sq_pos : 0 < L ^ 28 := by positivity
  have h_pow_pos : 0 < L ^ 53 := by positivity
  have pade_approx_main : (46000 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have key : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q) ≤
      (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) := by
    have n1_bound : (n1 : ℝ) ≤ 6 * 10 ^ 5 * L ^ 23 := by linarith
    have e1 : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) ≤ (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) :=
      mul_le_mul_of_nonneg_left n1_bound (by positivity)
    rw [← h_approx_2]
    calc (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q)
        ≤ ((4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23)) * (Real.log 4 + 7 / 2 * q) :=
          mul_le_mul_of_nonneg_right e1 h_poly_coeff_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  refine lt_of_le_of_lt key ?_
  have e2 : (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) =
      (2 * 10 ^ 5 * L ^ 28) * (192 * 10 ^ 10 * L ^ 53) := by ring
  have eval_rename_sum_inr_eq_aeval_map : 2 * 10 ^ 5 * L ^ 28 * L ^ 56 * Real.log 2 =
      (2 * 10 ^ 5 * L ^ 28) * (L ^ 53 * L ^ 3 * Real.log 2) := by ring
  rw [e2, eval_rename_sum_inr_eq_aeval_map]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have : L ^ 53 * (46000 : ℝ) ^ 3 * 0.6931471803 ≤ L ^ 53 * L ^ 3 * Real.log 2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left pade_approx_main h_pow_pos.le) h_log_two_nonneg.le (by norm_num) (by positivity)
  nlinarith

end elliptic_torsion_conjecture.weierstrass_period_bounds
