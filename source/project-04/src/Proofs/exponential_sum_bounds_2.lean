module
public import Proofs.periodic_auxiliary_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem

open Real

private lemma exponential_sum_error_bound_period_pair_main_theorem {p N T : ℕ} {l w : ℝ} (hl : 0 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (intertwining_structured_decomposition_partition_3 : (p : ℝ) ≤ exp (l / 100)) (h_intro_37 : N ≤ p ^ 4) :
    error_bound_expression_period_pair_main_theorem p N T l w ≤ 2 * exp (4 * (l / 100) + (4 * (l / 100) + T + l) +
      2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)) := by
  have nonneg_eight_m0 : (p : ℝ) ^ 4 ≤ exp (4 * (l / 100)) := by
    calc (p : ℝ) ^ 4 ≤ exp (l / 100) ^ 4 := by gcongr
      _ = exp (4 * (l / 100)) := by rw [← Real.exp_nat_mul]; norm_num
  have hN : (N : ℝ) ≤ exp (4 * (l / 100)) :=
    le_trans (by exact_mod_cast h_intro_37) nonneg_eight_m0
  have h2 : (2 : ℝ) ^ T ≤ exp T := by
    calc (2 : ℝ) ^ T ≤ exp 1 ^ T := by
          gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = exp T := by rw [← Real.exp_nat_mul, mul_one]
  have h_submodule_pow_le : ((p : ℝ) / w) ^ 2 ≤ exp (4 * (l / 100)) := by
    calc ((p : ℝ) / w) ^ 2 = ((p : ℝ) * w⁻¹) ^ 2 := by rw [div_eq_mul_inv]
      _ ≤ (exp (l / 100) * exp (l / 100)) ^ 2 := by
          gcongr
      _ = exp (4 * (l / 100)) := by rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  have hX : (p : ℝ) ^ 4 * (N * 2 ^ T * exp l) *
      (((p : ℝ) / w) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 ≤
      exp (4 * (l / 100) + (4 * (l / 100) + T + l) + 2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)) := by
    calc _ ≤ exp (4 * (l / 100)) * (exp (4 * (l / 100)) * exp T * exp l) *
          (exp (4 * (l / 100)) * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 := by gcongr
      _ = _ := by rw [sq]; simp only [← Real.exp_add]; ring_nf
  have h1 : 1 ≤ exp (4 * (l / 100) + (4 * (l / 100) + T + l) +
      2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)) := Real.one_le_exp (by positivity)
  unfold error_bound_expression_period_pair_main_theorem
  linarith

private lemma exponential_sum_ratio_bound {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (intertwining_structured_decomposition_partition_3 : (p : ℝ) ≤ exp (l / 100)) (h_intro_37 : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) :
    5 * error_bound_expression_period_pair_main_theorem p N T l w / exp (-(3 * l ^ 2 * T)) ≤ exp (4 * l ^ 2 * T) := by
  have hM := exponential_sum_error_bound_period_pair_main_theorem (T := T) (by linarith) hw hwl intertwining_structured_decomposition_partition_3 h_intro_37
  set Q := 4 * (l / 100) + (4 * (l / 100) + T + l) + 2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)
    with q_zero_eq
  have l_ne_one : 1 ≤ l := by linarith
  have hll : l ≤ l ^ 15 := le_self_pow₀ l_ne_one (by norm_num)
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ l_ne_one) hT
  have linear_le_tower : (10 : ℝ) ^ 16 ≤ l ^ 2 := by
    calc (10 : ℝ) ^ 16 = (10 ^ 8) ^ 2 := by norm_num
      _ ≤ l ^ 2 := by gcongr
  have hQ : 9 + Q + 3 * l ^ 2 * T ≤ 4 * l ^ 2 * T := by
    have h_power_eq : 150 * l * (l ^ 7) ^ 2 = 150 * l ^ 15 := by ring
    have pow_k_eq_16 : (10 : ℝ) ^ 16 * T ≤ l ^ 2 * T := by gcongr
    rw [q_zero_eq, h_power_eq]
    linarith
  have h5 : 5 * error_bound_expression_period_pair_main_theorem p N T l w ≤ exp 9 * exp Q := by
    have eval_sum_result : (10 : ℝ) ≤ exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_right eval_sum_result (exp_pos Q).le]
  rw [Real.exp_neg, div_inv_eq_mul]
  calc 5 * error_bound_expression_period_pair_main_theorem p N T l w * exp (3 * l ^ 2 * T) ≤ exp 9 * exp Q * exp (3 * l ^ 2 * T) :=
        mul_le_mul_of_nonneg_right h5 (exp_pos _).le
    _ = exp (9 + Q + 3 * l ^ 2 * T) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ exp (4 * l ^ 2 * T) := Real.exp_le_exp.mpr hQ

private lemma support_count_degree_bound {T : ℕ} {l : ℝ} (hl : 0 < l) :
    ((2 * (frequency_count l T * (2 * T)) : ℕ) : ℝ) ≤ 4 * T * (2 * (T / l ^ 5) + 3) := by
  have hc : (⌈l ^ 2 * T / l ^ 7⌉₊ : ℝ) < T / l ^ 5 + 1 := by
    have h : l ^ 2 * T / l ^ 7 = T / l ^ 5 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [← h]
    exact Nat.ceil_lt_add_one (by positivity)
  have valuation_subring_integral_2 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  unfold frequency_count
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hc.le valuation_subring_integral_2]

theorem key_exponential_bound_result : key_exponential_bound := by
  intro p N T l w _ hl hw hwl intertwining_structured_decomposition_partition_3 hT _ h_intro_37 h_degree_le_n
  have h_last_bound_2 : 0 < l := by linarith
  have l_ne_one : 1 ≤ l := by linarith
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ l_ne_one) hT
  have valuation_subring_integral_2 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have valuation_bound_submodule_2 : N ≠ 0 := by
    rintro rfl
    have h0 : (T : ℝ) ^ 2 ≤ 0 := by exact_mod_cast (show T ^ 2 ≤ 0 by simpa using h_degree_le_n)
    nlinarith
  have h_poly_coeff_nonneg : 0 ≤ 5 * error_bound_expression_period_pair_main_theorem p N T l w / exp (-(3 * l ^ 2 * T)) := by
    unfold error_bound_expression_period_pair_main_theorem; positivity
  have hA := exponential_sum_ratio_bound hl hw hwl intertwining_structured_decomposition_partition_3 h_intro_37 hT
  have hE := support_count_degree_bound (T := T) h_last_bound_2
  have hu : l ^ 2 * (T / l ^ 5) * 10 ^ 24 ≤ T := by
    have h3 : (10 : ℝ) ^ 24 ≤ l ^ 3 := by
      calc (10 : ℝ) ^ 24 = (10 ^ 8) ^ 3 := by norm_num
        _ ≤ l ^ 3 := by gcongr
    have h : l ^ 2 * (T / l ^ 5) = T / l ^ 3 := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [h, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h3 valuation_subring_integral_2
  have h_t : (10 : ℝ) ^ 104 * l ^ 2 ≤ T := by
    have h13 : (10 : ℝ) ^ 104 ≤ l ^ 13 := by
      calc (10 : ℝ) ^ 104 = (10 ^ 8) ^ 13 := by norm_num
        _ ≤ l ^ 13 := by gcongr
    calc (10 : ℝ) ^ 104 * l ^ 2 ≤ l ^ 13 * l ^ 2 := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT
  have h_scaled_bound_4 : (T : ℝ) ^ 2 ≤ 10 ^ 13 * N := by exact_mod_cast h_degree_le_n
  have v_le_bound_expr : ((2 * (frequency_count l T * (2 * T)) : ℕ) : ℝ) * (4 * l ^ 2 * T) ≤ N * (T * log 2) := by
    have s1 := mul_le_mul_of_nonneg_right hE (by positivity : (0 : ℝ) ≤ 4 * l ^ 2 * T)
    have s2 : 4 * T * (2 * (T / l ^ 5) + 3) * (4 * l ^ 2 * T) =
        32 * T ^ 2 * (l ^ 2 * (T / l ^ 5)) + 48 * (l ^ 2 * T ^ 2) := by ring
    have main_theorem_chain_2_main_implication_chains := mul_le_mul_of_nonneg_left hu (sq_nonneg (T : ℝ))
    have main_theorem_chain_3_main_implication_chains := mul_le_mul_of_nonneg_right h_t (sq_nonneg (T : ℝ))
    have hypotheses_implication_chain := mul_le_mul_of_nonneg_right h_scaled_bound_4 valuation_subring_integral_2
    have e6_weight_finset := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (mul_nonneg (Nat.cast_nonneg N) valuation_subring_integral_2 : (0 : ℝ) ≤ N * T)
    have e7_weight_finset : (0 : ℝ) ≤ N * T := mul_nonneg (Nat.cast_nonneg N) valuation_subring_integral_2
    have h_combined_bound : (0 : ℝ) ≤ T ^ 3 := pow_nonneg valuation_subring_integral_2 3
    nlinarith
  calc (5 * error_bound_expression_period_pair_main_theorem p N T l w / exp (-(3 * l ^ 2 * T))) ^ (2 * (frequency_count l T * (2 * T)))
      ≤ exp (4 * l ^ 2 * T) ^ (2 * (frequency_count l T * (2 * T))) := by gcongr
    _ = exp (((2 * (frequency_count l T * (2 * T)) : ℕ) : ℝ) * (4 * l ^ 2 * T)) := by
        rw [← Real.exp_nat_mul]
    _ ≤ exp (N * (T * log 2)) := Real.exp_le_exp.mpr v_le_bound_expr
    _ = (exp (log 2) ^ T) ^ N := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ = ((2 : ℝ) ^ T) ^ N := by rw [Real.exp_log two_pos]
    _ < (((2 ^ T : ℕ) : ℝ) + 1) ^ N := by
        push_cast
        exact pow_lt_pow_left₀ (by linarith) (by positivity) valuation_bound_submodule_2

end valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem
