module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.complex_analytic_bound_2

set_option maxHeartbeats 800000 in
theorem analytic_bound_complex {r_val T β matrix_entrywise_analytic_analytic_matrix_implicit_function k ε t lo delta_mul_preserves_relation ny h_finite_place_log epsilon_param_2 Or : ℝ} (hT : 100 ≤ r_val) (h_one_le_t_pow_2 : T = r_val ^ 30)
    (hβ : 0 < β) (h_key_result_3 : β ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (hk : 0 ≤ k)
    (hOr : Or = k * matrix_entrywise_analytic_analytic_matrix_implicit_function * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ)))
    (hε : β / (2 * r_val) ≤ ε) (h_norm_product_lt_one : ε ≤ β) (height_of_finite_family_nonneg : 0 ≤ t) (ht : t ≤ β * r_val ^ 3) (h_lo_nonneg_2 : 0 ≤ lo)
    (hlo : lo ≤ β * r_val ^ 3) (h_delta_nonneg : 0 ≤ delta_mul_preserves_relation) (h_special_eigvec_2 : delta_mul_preserves_relation ≤ r_val ^ (-145 : ℤ)) (hy0 : 0 ≤ ny)
    (hy : ny ^ 2 ≤ r_val ^ 6) (hF0 : 0 ≤ h_finite_place_log) (hF : h_finite_place_log ^ 2 ≤ r_val) (h_orthogonal_nilpotent : 0 ≤ epsilon_param_2) (hω : epsilon_param_2 ^ 2 ≤ r_val ^ 6 + 1) :
    t * delta_mul_preserves_relation + 20 * β * T ^ (-20 : ℤ) + 4 * T ^ (-9 : ℤ) * (t * h_finite_place_log + ε * ny) +
      epsilon_param_2 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) + 2 * ε * (20 * β * T ^ (-20 : ℤ) + Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function) + lo * delta_mul_preserves_relation +
        β * (ny + 1) * T ^ (-8 : ℤ) + β * Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function ^ 2) + t * h_finite_place_log * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / matrix_entrywise_analytic_analytic_matrix_implicit_function))) ≤
      ε * r_val ^ (-31 : ℤ) := by
  have hu : 0 < r_val := by linarith
  have h_sup_nonneg : 0 < matrix_entrywise_analytic_analytic_matrix_implicit_function := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  set v := r_val⁻¹ with boolean_component_weight
  have cons_le_sum_pairs : 0 < v := inv_pos.mpr hu
  have huv : r_val * v = 1 := mul_inv_cancel₀ hu.ne'
  have hv1 : v ≤ 1 / 100 := by
    rw [boolean_component_weight, inv_le_comm₀ hu (by norm_num)]
    norm_num
    linarith
  have r : ∀ m n : ℕ, r_val ^ m * v ^ (m + n) = v ^ n := fun m n => by
    rw [pow_add, ← mul_assoc, ← mul_pow, huv, one_pow, one_mul]
  have vec_mul_matrix_col_expansion : ∀ m n : ℕ, m ≤ n → v ^ n ≤ v ^ m := fun m n h =>
    pow_le_pow_of_le_one cons_le_sum_pairs.le (by linarith) h
  have hz : ∀ n : ℕ, r_val ^ (-(n : ℤ)) = v ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, boolean_component_weight, inv_pow]
  have w_matrix_bound : ∀ n : ℕ, T ^ (-(n : ℤ)) = v ^ (30 * n) := fun n => by
    rw [h_one_le_t_pow_2, zpow_neg, zpow_natCast, ← pow_mul, boolean_component_weight, inv_pow]
  have cast_expansion_eq : T ^ (-8 : ℤ) = v ^ 240 := by
    rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, w_matrix_bound]
  have h_t_sq_ge_9 : T ^ (-9 : ℤ) = v ^ 270 := by
    rw [show (-9 : ℤ) = -((9 : ℕ) : ℤ) by norm_num, w_matrix_bound]
  have h_t_le_sq : T ^ (-20 : ℤ) = v ^ 600 := by
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, w_matrix_bound]
  have h31 : r_val ^ (-31 : ℤ) = v ^ 31 := by
    rw [show (-31 : ℤ) = -((31 : ℕ) : ℤ) by norm_num, hz]
  have h_delta_bound_12 : delta_mul_preserves_relation ≤ v ^ 145 := by
    rw [show (-145 : ℤ) = -((145 : ℕ) : ℤ) by norm_num, hz] at h_special_eigvec_2
    exact h_special_eigvec_2
  have iterated_tower_bounds_3 : T ^ 2 = r_val ^ 60 := by rw [h_one_le_t_pow_2]; ring
  have h_mul_le_16 : √T = r_val ^ 15 := by
    rw [h_one_le_t_pow_2, show r_val ^ 30 = (r_val ^ 15) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [iterated_tower_bounds_3, h_t_sq_ge_9, cast_expansion_eq, h_mul_le_16] at hOr
  rw [h_t_le_sq, h_t_sq_ge_9, cast_expansion_eq, h31]
  have h_sq_le_imp_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at this
  have h1 : 1 ≤ r_val ^ 3 := one_le_pow₀ (by linarith)
  have hny : ny ≤ r_val ^ 3 := h_sq_le_imp_le _ _ hy0 (by positivity) (by nlinarith)
  have log_lead_exists : h_finite_place_log ≤ r_val := h_sq_le_imp_le _ _ hF0 hu.le (by nlinarith)
  have h_norm_pos_4 : epsilon_param_2 ≤ 2 * r_val ^ 3 := h_sq_le_imp_le _ _ h_orthogonal_nilpotent (by positivity) (by nlinarith)
  have ny_le_bound : ny + 1 ≤ 2 * r_val ^ 3 := by linarith
  have beta_upper_bound : β ≤ 2 * ε * r_val := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r_val)).mp hε
    linarith
  have ht' : t ≤ 2 * ε * r_val ^ 4 := by
    calc t ≤ β * r_val ^ 3 := ht
      _ ≤ (2 * ε * r_val) * r_val ^ 3 := by gcongr
      _ = 2 * ε * r_val ^ 4 := by ring
  have hW : r_val ^ 60 * (6 * (4 * v ^ 270) * r_val ^ 15 + v ^ 240) = 24 * v ^ 195 + v ^ 180 := by
    have a : r_val ^ 75 * v ^ 270 = v ^ 195 := r 75 195
    have b : r_val ^ 60 * v ^ 240 = v ^ 180 := r 60 180
    linear_combination 24 * a + b
  have h_or_eq_expr : Or = k * matrix_entrywise_analytic_analytic_matrix_implicit_function * β * (24 * v ^ 195 + v ^ 180) := by
    rw [hOr]; linear_combination (k * matrix_entrywise_analytic_analytic_matrix_implicit_function * β) * hW
  have h_prod_bound_2 : 24 * v ^ 195 + v ^ 180 ≤ 25 * v ^ 180 := by
    have := vec_mul_matrix_col_expansion 180 195 (by norm_num); linarith
  have h_w_nonneg : 0 ≤ 24 * v ^ 195 + v ^ 180 := by positivity
  have e1 : β * (24 * v ^ 195 + v ^ 180) ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * (25 * v ^ 180) := mul_le_mul h_key_result_3 h_prod_bound_2 h_w_nonneg h_sup_nonneg.le
  have germ_valuation_axioms : Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h h_sup_nonneg), h_or_eq_expr]
      have := mul_le_mul_of_nonneg_left h_prod_bound_2 (mul_nonneg (mul_nonneg h.le h_sup_nonneg.le) hβ.le)
      linarith
  have etale_lifting : β * Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function ^ 2) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h (pow_pos h_sup_nonneg 2)), h_or_eq_expr]
      have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg h.le h_sup_nonneg.le) hβ.le)
      linarith
  have general_block_matrix : √(2 * Or / k) / matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ 8 * v ^ 90 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, div_zero, Real.sqrt_zero, zero_div]; positivity
    · rw [div_le_iff₀ h_sup_nonneg]
      have h2 : 2 * Or / k ≤ (8 * v ^ 90 * matrix_entrywise_analytic_analytic_matrix_implicit_function) ^ 2 := by
        rw [div_le_iff₀ h, h_or_eq_expr]
        have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.le) h_sup_nonneg.le)
        have : 0 ≤ k * matrix_entrywise_analytic_analytic_matrix_implicit_function ^ 2 * v ^ 180 := by positivity
        linarith
      calc √(2 * Or / k) ≤ √((8 * v ^ 90 * matrix_entrywise_analytic_analytic_matrix_implicit_function) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 8 * v ^ 90 * matrix_entrywise_analytic_analytic_matrix_implicit_function := Real.sqrt_sq (by positivity)
  have idempotent_commutes_with_a : 20 * β * v ^ 600 ≤ 40 * ε * v ^ 85 := by
    calc 20 * β * v ^ 600 ≤ 20 * (2 * ε * r_val) * v ^ 600 := by gcongr
      _ = 40 * ε * (r_val ^ 1 * v ^ (1 + 599)) := by ring
      _ = 40 * ε * v ^ 599 := by rw [r]
      _ ≤ 40 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (vec_mul_matrix_col_expansion 85 599 (by norm_num)) (by linarith)
  have prime_bound : Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function) ≤ 50 * ε * v ^ 85 := by
    calc Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function) ≤ 25 * β * v ^ 180 := germ_valuation_axioms
      _ ≤ 25 * (2 * ε * r_val) * v ^ 180 := by gcongr
      _ = 50 * ε * (r_val ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (vec_mul_matrix_col_expansion 85 179 (by norm_num)) (by linarith)
  have e_map_i_idempotent : lo * delta_mul_preserves_relation ≤ 2 * ε * v ^ 85 := by
    calc lo * delta_mul_preserves_relation ≤ (β * r_val ^ 3) * v ^ 145 := mul_le_mul hlo h_delta_bound_12 h_delta_nonneg (by positivity)
      _ ≤ ((2 * ε * r_val) * r_val ^ 3) * v ^ 145 := by gcongr
      _ = 2 * ε * (r_val ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (vec_mul_matrix_col_expansion 85 141 (by norm_num)) (by linarith)
  have finset_product_norm_ratio : β * (ny + 1) * v ^ 240 ≤ 4 * ε * v ^ 85 := by
    calc β * (ny + 1) * v ^ 240 ≤ (2 * ε * r_val) * (2 * r_val ^ 3) * v ^ 240 := by gcongr
      _ = 4 * ε * (r_val ^ 4 * v ^ (4 + 236)) := by ring
      _ = 4 * ε * v ^ 236 := by rw [r]
      _ ≤ 4 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (vec_mul_matrix_col_expansion 85 236 (by norm_num)) (by linarith)
  have exp_decay_factor : β * Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function ^ 2) ≤ 50 * ε * v ^ 85 := by
    calc β * Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function ^ 2) ≤ 25 * β * v ^ 180 := etale_lifting
      _ ≤ 25 * (2 * ε * r_val) * v ^ 180 := by gcongr
      _ = 50 * ε * (r_val ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (vec_mul_matrix_col_expansion 85 179 (by norm_num)) (by linarith)
  have g : 4 * v ^ 270 + √(2 * Or / k) / matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ 12 * v ^ 90 := by
    have := vec_mul_matrix_col_expansion 90 270 (by norm_num); linarith
  have eval_shifted : t * h_finite_place_log * (4 * v ^ 270 + √(2 * Or / k) / matrix_entrywise_analytic_analytic_matrix_implicit_function) ≤ 24 * ε * v ^ 85 := by
    calc t * h_finite_place_log * (4 * v ^ 270 + √(2 * Or / k) / matrix_entrywise_analytic_analytic_matrix_implicit_function) ≤ (2 * ε * r_val ^ 4) * r_val * (12 * v ^ 90) := by
          gcongr
      _ = 24 * ε * (r_val ^ 5 * v ^ (5 + 85)) := by ring
      _ = 24 * ε * v ^ 85 := by rw [r]
  have eg : ε ^ 2 * ((ny + 1) * v ^ 240) ≤ 2 * ε ^ 2 * v ^ 85 := by
    calc ε ^ 2 * ((ny + 1) * v ^ 240) ≤ ε ^ 2 * ((2 * r_val ^ 3) * v ^ 240) := by gcongr
      _ = 2 * ε ^ 2 * (r_val ^ 3 * v ^ (3 + 237)) := by ring
      _ = 2 * ε ^ 2 * v ^ 237 := by rw [r]
      _ ≤ 2 * ε ^ 2 * v ^ 85 := mul_le_mul_of_nonneg_left (vec_mul_matrix_col_expansion 85 237 (by norm_num)) (by positivity)
  have hI : 20 * β * v ^ 600 + Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function) + lo * delta_mul_preserves_relation + β * (ny + 1) * v ^ 240 + β * Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function ^ 2) +
      t * h_finite_place_log * (4 * v ^ 270 + √(2 * Or / k) / matrix_entrywise_analytic_analytic_matrix_implicit_function) ≤ 170 * ε * v ^ 85 := by linarith
  have hI2 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ 2 * ε)
  have h_projection : v ^ 3 ≤ 1 / 1000000 := by
    calc v ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ cons_le_sum_pairs.le hv1 3
      _ = 1 / 1000000 := by norm_num
  have hX : ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function) + lo * delta_mul_preserves_relation +
      β * (ny + 1) * v ^ 240 + β * Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function ^ 2) + t * h_finite_place_log * (4 * v ^ 270 + √(2 * Or / k) / matrix_entrywise_analytic_analytic_matrix_implicit_function)) ≤
      (ε * v ^ 41) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 342 * v ^ 3 ≤ 1) (by positivity : 0 ≤ ε ^ 2 * v ^ 82)
    linarith
  have hs := Real.sqrt_le_sqrt hX
  rw [Real.sqrt_sq (by positivity)] at hs
  have group_element_matrix_bound : epsilon_param_2 * √(ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function) + lo * delta_mul_preserves_relation +
      β * (ny + 1) * v ^ 240 + β * Or / (k * matrix_entrywise_analytic_analytic_matrix_implicit_function ^ 2) + t * h_finite_place_log * (4 * v ^ 270 + √(2 * Or / k) / matrix_entrywise_analytic_analytic_matrix_implicit_function))) ≤
      2 * ε * v ^ 38 := by
    calc _ ≤ (2 * r_val ^ 3) * (ε * v ^ 41) := mul_le_mul h_norm_pos_4 hs (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * ε * (r_val ^ 3 * v ^ (3 + 38)) := by ring
      _ = 2 * ε * v ^ 38 := by rw [r]
  have S1 : t * delta_mul_preserves_relation ≤ 2 * ε * v ^ 85 := by
    calc t * delta_mul_preserves_relation ≤ (2 * ε * r_val ^ 4) * v ^ 145 := mul_le_mul ht' h_delta_bound_12 h_delta_nonneg (by positivity)
      _ = 2 * ε * (r_val ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (vec_mul_matrix_col_expansion 85 141 (by norm_num)) (by linarith)
  have sl2_triple_structure_matrix_determinant_diophantine_approximation : 4 * v ^ 270 * (t * h_finite_place_log + ε * ny) ≤ 12 * ε * v ^ 85 := by
    have h5 : r_val ^ 3 ≤ r_val ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 4 * v ^ 270 * (t * h_finite_place_log + ε * ny) ≤ 4 * v ^ 270 * ((2 * ε * r_val ^ 4) * r_val + ε * r_val ^ 5) := by
          gcongr
          exact hny.trans h5
      _ = 12 * ε * (r_val ^ 5 * v ^ (5 + 265)) := by ring
      _ = 12 * ε * v ^ 265 := by rw [r]
      _ ≤ 12 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (vec_mul_matrix_col_expansion 85 265 (by norm_num)) (by linarith)
  have h_sqrt_three_bound : v ^ 85 ≤ v ^ 38 := vec_mul_matrix_col_expansion 38 85 (by norm_num)
  have h7 : v ^ 7 ≤ 1 / 100 := by
    calc v ^ 7 ≤ v ^ 1 := vec_mul_matrix_col_expansion 1 7 (by norm_num)
      _ ≤ 1 / 100 := by simpa using hv1
  have hfin : 56 * v ^ 38 ≤ v ^ 31 := by
    have := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ v ^ 31)
    have : (0 : ℝ) ≤ v ^ 31 := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left h_sqrt_three_bound hε0.le
  have := mul_le_mul_of_nonneg_left hfin hε0.le
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.complex_analytic_bound_2
