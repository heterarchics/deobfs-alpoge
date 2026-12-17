module
public import Proofs.p_adic_lattice_points

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds

open Real

namespace log_polynomial_growth_bound

theorem log_polynomial_bound_log_polynomial_growth_bound (p T : ℕ) (hp : 1 ≤ p) (hT : 1 ≤ T) (h_cd_positive : T ≤ p ^ 2) :
    Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) ≤ 19 * T * (1 + Real.log p) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h_t_le_p_sq : (T : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast h_cd_positive
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp'
  have h_lattice_le_t : Real.log T ≤ 2 * Real.log p := by
    have h2 := Real.log_le_log (by linarith) h_t_le_p_sq
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have bit_length_le_threshold : Real.log 7 ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 by norm_num)
    linarith
  have h_iterate_bound_8 : Real.log 14 ≤ 13 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 14 by norm_num)
    linarith
  have hpos : (0 : ℝ) < p := by linarith
  have h_t_pos_2 : (0 : ℝ) < T := by linarith
  have hL : Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) =
      Real.log 7 + 10 * Real.log p + T * (Real.log 14 + 2 * Real.log T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hL]
  nlinarith [mul_le_mul_of_nonneg_left h_lattice_le_t h_t_pos_2.le, mul_le_mul_of_nonneg_left h_iterate_bound_8 h_t_pos_2.le,
    mul_le_mul_of_nonneg_left hT' lp]

end log_polynomial_growth_bound

theorem is_polynomial_coefficient_valuation_bounds_2 : log_polynomial_growth_bound := by
  intro d p T h hp hT h_cd_positive hh
  have hL := log_polynomial_growth_bound.log_polynomial_bound_log_polynomial_growth_bound p T hp hT h_cd_positive
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp'
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hS : loc_scale d h p = 10 ^ 8 + 10 ^ 4 * d * (h + Real.log p + 1) := rfl
  set S := loc_scale d h p
  set x : ℝ := d * (1 + Real.log p) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxS : 10 ^ 4 * x ≤ S := by
    rw [hS, hx]
    nlinarith [mul_nonneg hd hh]
  have valuation_subring_integrality_6 : 10 ^ 8 ≤ S := by
    rw [hS]
    have : 0 ≤ (d : ℝ) * (h + Real.log p + 1) := by positivity
    linarith
  have tower_degree_lower_bound : (d : ℝ) * Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) ≤ 19 * T * x := by
    rw [hx]
    nlinarith [mul_le_mul_of_nonneg_left hL hd]
  have eval_nonzero_5 : (T : ℝ) * (10 ^ 4 * x) ≤ T * S := mul_le_mul_of_nonneg_left hxS (by linarith)
  have hST : S * (T + 3) ≤ S * (4 * T) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_st_product_bound : 10 ^ 8 * (S * T) ≤ S * (S * T) :=
    mul_le_mul_of_nonneg_right valuation_subring_integrality_6 (by nlinarith)
  nlinarith

end valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds
