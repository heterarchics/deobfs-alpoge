module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

theorem rational_expression_upper_bound {S L l a lq k R : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (h_finrank_le_s : L ^ 40 ≤ S) (hl : S ^ 60 ≤ l)
    (h_log_le_self : Real.log l ≤ L) (ha0 : 0 ≤ a) (ha : a ≤ 4 * S ^ (-(1 / 2) : ℝ)) (zero_character_bounded_denominator : 0 ≤ lq)
    (hq : lq ≤ S ^ (1 / 4 : ℝ)) (k_at_least_three : 3 ≤ k) (algebra_map_mem_2 : k ≤ L ^ 2) (hR1 : 1 ≤ R) (hR : R ≤ 100 * l * L ^ 2 + 4) :
    (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) + 2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) /
      (k * l) ≤ l * L ^ 40 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have h_smooth_number_bound : S ≤ l := le_trans (le_self_pow₀ hS1 (by norm_num)) hl
  have h_last_bound_4 : 0 < l := by linarith
  have l_pos : 0 < L := by linarith
  have transition_matrix_existence : 0 < k := by linarith
  have r_nonneg : 0 < R := by linarith
  have one_minus_s_sq : S ^ (1 / 4 : ℝ) ≤ S := by
    have h := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    simpa using h
  have hneg : S ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  have H_product_rule : S ^ (1 / 4 : ℝ) * S ^ (-(1 / 2) : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hS0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  have hq4 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg hS0.le _
  have v_le_bound_expr : lq * (l * a + 4) ≤ 8 * l := by
    have h1 : lq * a ≤ 4 := by
      calc lq * a ≤ S ^ (1 / 4 : ℝ) * (4 * S ^ (-(1 / 2) : ℝ)) := mul_le_mul hq ha ha0 hq4
        _ = 4 * (S ^ (1 / 4 : ℝ) * S ^ (-(1 / 2) : ℝ)) := by ring
        _ ≤ 4 := by linarith
    have h2 : lq ≤ l := by linarith
    nlinarith
  have ha4 : a ≤ 4 := by linarith
  have log_4_le_3 : 4 ≤ l := by linarith
  have hsum : l + l * a + 4 ≤ 6 * l := by nlinarith
  have h_poly_coeff_nonneg : 0 ≤ l * a + 4 := by positivity
  have analytic_approx_3 : lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) ≤ 960 * k ^ 2 * l ^ 2 := by
    have e : lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) =
        20 * k ^ 2 * (lq * (l * a + 4)) * (l + l * a + 4) := by ring
    rw [e]
    calc 20 * k ^ 2 * (lq * (l * a + 4)) * (l + l * a + 4) ≤ 20 * k ^ 2 * (8 * l) * (6 * l) :=
          mul_le_mul (mul_le_mul_of_nonneg_left v_le_bound_expr (by positivity)) hsum (by positivity)
            (by positivity)
      _ = 960 * k ^ 2 * l ^ 2 := by ring
  have transfer_prop_a : k ^ 2 ≤ L ^ 4 := by
    calc k ^ 2 ≤ (L ^ 2) ^ 2 := pow_le_pow_left₀ transition_matrix_existence.le algebra_map_mem_2 2
      _ = L ^ 4 := by ring
  have hL2 : 4 ≤ L ^ 2 := by nlinarith
  have h_lift_mem_span : 16 ≤ l * L ^ 2 := by nlinarith
  have hR' : R ≤ 104 * l * L ^ 2 := by nlinarith
  have valuation_compat : R ^ 2 ≤ 10816 * l ^ 2 * L ^ 4 := by
    calc R ^ 2 ≤ (104 * l * L ^ 2) ^ 2 := pow_le_pow_left₀ r_nonneg.le hR' 2
      _ = 10816 * l ^ 2 * L ^ 4 := by ring
  have galois_gl_finite_fiber_4 : (416 : ℝ) ≤ L ^ 9 := by
    calc (416 : ℝ) ≤ 2 ^ 9 := by norm_num
      _ ≤ L ^ 9 := pow_le_pow_left₀ (by norm_num) hL 9
  have hX : 4 * k ^ 2 * R ≤ l * L ^ 15 := by
    calc 4 * k ^ 2 * R ≤ 4 * L ^ 4 * (104 * l * L ^ 2) :=
          mul_le_mul (by linarith) hR' r_nonneg.le (by positivity)
      _ = 416 * (l * L ^ 6) := by ring
      _ ≤ L ^ 9 * (l * L ^ 6) := mul_le_mul_of_nonneg_right galois_gl_finite_fiber_4 (by positivity)
      _ = l * L ^ 15 := by ring
  have h_pos_x : 0 < 4 * k ^ 2 * R := by positivity
  have nonvanishing_log_representation : Real.log (4 * k ^ 2 * R) ≤ 16 * L := by
    calc Real.log (4 * k ^ 2 * R) ≤ Real.log (l * L ^ 15) := Real.log_le_log h_pos_x hX
      _ = Real.log l + 15 * Real.log L := by
          rw [Real.log_mul h_last_bound_4.ne' (by positivity), Real.log_pow]
          push_cast
          ring
      _ ≤ L + 15 * L := by
          have h := Real.log_le_sub_one_of_pos l_pos
          linarith
      _ = 16 * L := by ring
  have k_j_bound : 9 ≤ k ^ 2 := by nlinarith
  have h_log_nonneg_29 : 0 ≤ Real.log (4 * k ^ 2 * R) := Real.log_nonneg (by nlinarith)
  have iterated_tower_bounds_3 : 2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R) ≤ k * (346112000 * l ^ 2 * L ^ 9) := by
    calc 2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R) =
          2000 * k * k ^ 2 * R ^ 2 * Real.log (4 * k ^ 2 * R) := by ring
      _ ≤ 2000 * k * L ^ 4 * (10816 * l ^ 2 * L ^ 4) * (16 * L) := by gcongr
      _ = k * (346112000 * l ^ 2 * L ^ 9) := by ring
  have h_k_pow_bound : k ≤ L ^ 9 := le_trans algebra_map_mem_2 (pow_le_pow_right₀ (by linarith) (by norm_num))
  have not_in_t1 : 960 * k ^ 2 * l ^ 2 ≤ k * (960 * l ^ 2 * L ^ 9) := by
    calc 960 * k ^ 2 * l ^ 2 = k * (960 * l ^ 2 * k) := by ring
      _ ≤ k * (960 * l ^ 2 * L ^ 9) := by gcongr
  have h_lower_bound_4 : (346112960 : ℝ) ≤ L ^ 31 := by
    calc (346112960 : ℝ) ≤ 2 ^ 31 := by norm_num
      _ ≤ L ^ 31 := pow_le_pow_left₀ (by norm_num) hL 31
  have hfin : k * (346112960 * l ^ 2 * L ^ 9) ≤ l * L ^ 40 * (k * l) := by
    calc k * (346112960 * l ^ 2 * L ^ 9) ≤ k * (L ^ 31 * l ^ 2 * L ^ 9) := by gcongr
      _ = l * L ^ 40 * (k * l) := by ring
  rw [div_le_iff₀ (by positivity)]
  linarith [analytic_approx_3, iterated_tower_bounds_3, not_in_t1, hfin]

end additive_combinatorics_sieve
