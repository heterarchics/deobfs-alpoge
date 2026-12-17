module
public import Proofs.nested_bound_construction

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

theorem asymptotic_product_bound : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side →
    1 ≤ power_25_ceil a x * f_i A₁ x * scaled_power_ceil C A₁ a x * composite_ceil C A₁ a x ∧
      ((power_25_ceil a x * f_i A₁ x * scaled_power_ceil C A₁ a x * composite_ceil C A₁ a x : ℕ) : ℝ) ≤ x ^ log_scale_factor C A₁ a := by
  intro C cp ϑ A₁ a
  refine ⟨2, ?_⟩
  intro x hx η n m L side h
  have hC : 1 ≤ C := h.c_lower_bound_3
  have hA : 20 ≤ A₁ := h.a1_lower_bound
  have hxpos : 0 < x := by linarith
  have hx0 : 0 ≤ x := hxpos.le
  have hx1 : 1 ≤ x := by linarith
  set b := max_a_four_plus_two a with b_def_2
  set K := ceil_t_pow C A₁ with h_k_def
  have hb : 6 ≤ b := by
    simp only [b_def_2, max_a_four_plus_two]
    linarith [le_max_right a 4]
  have h_k_lower_bound_2 : 30 ≤ K := by
    simp only [h_k_def, ceil_t_pow]
    omega
  have hKr : (30 : ℝ) ≤ K := by exact_mod_cast h_k_lower_bound_2
  set s := C * b * (K : ℝ) ^ 3 with h_s_def
  have h_one_le_pow_2 : (27000 : ℝ) ≤ (K : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30) hKr 3
    norm_num at this
    linarith
  have h_k_sq_le_k_cube : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_derivative_bound_2 : 25 * b ≤ b * (K : ℝ) ^ 3 := by nlinarith
  have hs1 : b * 25 ≤ s := by
    have : b * (K : ℝ) ^ 3 ≤ C * (b * (K : ℝ) ^ 3) := le_mul_of_one_le_left (by positivity) hC
    rw [h_s_def]
    nlinarith
  have pfaffian_as_determinant_of_submatrix : b * K * K * C ≤ s := by
    calc b * K * K * C = (C * b) * (K : ℝ) ^ 2 := by ring
      _ ≤ (C * b) * (K : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h_k_sq_le_k_cube (by positivity)
      _ = s := by rw [h_s_def]
  have hs0 : 0 ≤ s := by rw [h_s_def]; positivity
  set w := x ^ s with h_w_def
  have hw1 : 1 ≤ w := Real.one_le_rpow hx1 hs0
  have hw0 : 0 ≤ w := by linarith
  set v := (x ^ A₁) ^ 2 with h_composed_bound
  have hv1 : 1 ≤ v := one_le_pow₀ (Real.one_le_rpow hx1 (by linarith))
  have cons_le_sum_pairs : 0 ≤ v := by linarith
  have e1 : power_with_clamped_exponent a x ^ 25 = x ^ (b * ((25 : ℕ) : ℝ)) := by
    simp only [power_with_clamped_exponent, ← b_def_2]
    rw [Real.rpow_mul_natCast hx0]
  have eval_rename_sum_inr_eq_aeval_map : iterated_power_two C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ)) := by
    simp only [iterated_power_two, iterated_power_one, power_with_clamped_exponent, ← b_def_2, ← h_k_def]
    rw [Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0]
  have bounded_rational_projection_from_linear_map : iterated_power_three C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ) * ((30 * K : ℕ) : ℝ)) := by
    rw [show iterated_power_three C A₁ a x = iterated_power_two C A₁ a x ^ (30 * K) from rfl, eval_rename_sum_inr_eq_aeval_map, ← Real.rpow_mul_natCast hx0]
  have h_v_pos : 0 < iterated_power_two C A₁ a x := by rw [eval_rename_sum_inr_eq_aeval_map]; exact Real.rpow_pos_of_pos hxpos _
  have kronecker_delta_pos : 0 < iterated_power_three C A₁ a x := by rw [bounded_rational_projection_from_linear_map]; exact Real.rpow_pos_of_pos hxpos _
  have h_iterated_pow : iterated_power_two C A₁ a x ^ C = x ^ (b * K * K * C) := by rw [eval_rename_sum_inr_eq_aeval_map, ← Real.rpow_mul hx0]
  have h_power_eq_2 : iterated_power_two C A₁ a x ^ (25 * C) = x ^ (b * K * K * C * ((25 : ℕ) : ℝ)) := by
    rw [eval_rename_sum_inr_eq_aeval_map, ← Real.rpow_mul hx0]
    congr 1
    push_cast
    ring
  have h_iterated_pow_three : iterated_power_three C A₁ a x ^ C = w ^ 30 := by
    rw [bounded_rational_projection_from_linear_map, ← Real.rpow_mul hx0, h_w_def, ← Real.rpow_mul_natCast hx0]
    congr 1
    rw [h_s_def]
    push_cast
    ring
  have h3C : iterated_power_two C A₁ a x ^ C ≤ w := by
    rw [h_iterated_pow, h_w_def]
    exact Real.rpow_le_rpow_of_exponent_le hx1 pfaffian_as_determinant_of_submatrix
  have rpow_nonneg_3 : 0 ≤ iterated_power_two C A₁ a x ^ C := Real.rpow_nonneg h_v_pos.le _
  have quadratic_form_real_part_nonnegativity : (power_25_ceil a x : ℝ) ≤ 2 * w := by
    have hy0 : 0 ≤ power_with_clamped_exponent a x ^ 25 := by rw [e1]; positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : power_with_clamped_exponent a x ^ 25 ≤ w := by
      rw [e1, h_w_def]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    simp only [power_25_ceil]
    linarith
  have h_comp_cond : (f_i A₁ x : ℝ) ≤ 2 * v := by
    have e : (x ^ (-A₁))⁻¹ ^ 2 = v := by rw [h_composed_bound, Real.rpow_neg hx0, inv_inv]
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (x ^ (-A₁))⁻¹ ^ 2 by positivity)
    simp only [f_i]
    rw [e] at hc ⊢
    linarith
  have hn1 : (scaled_power_ceil C A₁ a x : ℝ) ≤ 2 * w ^ 25 := by
    have hy0 : 0 ≤ iterated_power_two C A₁ a x ^ (25 * C) := Real.rpow_nonneg h_v_pos.le _
    have hc := Nat.ceil_lt_add_one hy0
    have hy : iterated_power_two C A₁ a x ^ (25 * C) ≤ w ^ 25 := by
      rw [h_power_eq_2, h_w_def, ← Real.rpow_mul_natCast hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; nlinarith)
    have w_pow_ge_one : 1 ≤ w ^ 25 := one_le_pow₀ hw1
    simp only [scaled_power_ceil]
    linarith
  have n1_bound : (0 : ℝ) ≤ scaled_power_ceil C A₁ a x := Nat.cast_nonneg _
  have hn2 : (composite_ceil C A₁ a x : ℝ) ≤ 442 * w ^ 60 := by
    have hB0 : 0 ≤ 10 * (iterated_power_two C A₁ a x ^ C * scaled_power_ceil C A₁ a x) + iterated_power_three C A₁ a x ^ C := by
      have := Real.rpow_nonneg kronecker_delta_pos.le C
      positivity
    have hB : 10 * (iterated_power_two C A₁ a x ^ C * scaled_power_ceil C A₁ a x) + iterated_power_three C A₁ a x ^ C ≤ 21 * w ^ 30 := by
      have h1 : iterated_power_two C A₁ a x ^ C * scaled_power_ceil C A₁ a x ≤ w * (2 * w ^ 25) := mul_le_mul h3C hn1 n1_bound hw0
      have h2 : w ^ 26 ≤ w ^ 30 := pow_le_pow_right₀ hw1 (by norm_num)
      have e : w * (2 * w ^ 25) = 2 * w ^ 26 := by ring
      rw [h_iterated_pow_three]
      linarith
    have hsq : (10 * (iterated_power_two C A₁ a x ^ C * scaled_power_ceil C A₁ a x) + iterated_power_three C A₁ a x ^ C) ^ 2 ≤ 441 * w ^ 60 := by
      calc (10 * (iterated_power_two C A₁ a x ^ C * scaled_power_ceil C A₁ a x) + iterated_power_three C A₁ a x ^ C) ^ 2 ≤ (21 * w ^ 30) ^ 2 :=
            pow_le_pow_left₀ hB0 hB 2
        _ = 441 * w ^ 60 := by ring
    have hc := Nat.ceil_lt_add_one (sq_nonneg (10 * (iterated_power_two C A₁ a x ^ C * scaled_power_ceil C A₁ a x) + iterated_power_three C A₁ a x ^ C))
    have h_pow_anti_le : 1 ≤ w ^ 60 := one_le_pow₀ hw1
    simp only [composite_ceil]
    linarith
  have hpos : ∀ y : ℝ, 0 < y → 0 < ⌈y⌉₊ := fun y hy => Nat.ceil_pos.2 hy
  refine ⟨?_, ?_⟩
  · have p0 : 0 < power_25_ceil a x := hpos _ (by rw [e1]; exact Real.rpow_pos_of_pos hxpos _)
    have p1 : 0 < f_i A₁ x := hpos _ (by have := Real.rpow_pos_of_pos hxpos (-A₁); positivity)
    have p2 : 0 < scaled_power_ceil C A₁ a x := hpos _ (Real.rpow_pos_of_pos h_v_pos _)
    have two_pow_le_ack_three : 0 < composite_ceil C A₁ a x := hpos _ (by
      have := Real.rpow_pos_of_pos kronecker_delta_pos C
      have := Real.rpow_nonneg h_v_pos.le C
      positivity)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p0 p1) p2) two_pow_le_ack_three
  · have nonvanishing_product_lambda_action_and_filtration : x ^ log_scale_factor C A₁ a = w ^ 200 * v * x ^ 20 := by
      have e : log_scale_factor C A₁ a = s * ((200 : ℕ) : ℝ) + A₁ * ((2 : ℕ) : ℝ) + 1 * ((20 : ℕ) : ℝ) := by
        simp only [log_scale_factor, ← b_def_2, ← h_k_def]
        rw [h_s_def]
        push_cast
        ring
      rw [e, Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0,
        Real.rpow_mul_natCast hx0, Real.rpow_one]
    have h_n_zero_zero : (0 : ℝ) ≤ power_25_ceil a x := Nat.cast_nonneg _
    have transition_matrix_existence : (0 : ℝ) ≤ f_i A₁ x := Nat.cast_nonneg _
    have h_pow_ne_zero_5 : (0 : ℝ) ≤ composite_ceil C A₁ a x := Nat.cast_nonneg _
    push_cast
    calc (power_25_ceil a x : ℝ) * f_i A₁ x * scaled_power_ceil C A₁ a x * composite_ceil C A₁ a x
        ≤ (2 * w) * (2 * v) * (2 * w ^ 25) * (442 * w ^ 60) := by
          apply mul_le_mul _ hn2 h_pow_ne_zero_5 (by positivity)
          apply mul_le_mul _ hn1 n1_bound (by positivity)
          exact mul_le_mul quadratic_form_real_part_nonnegativity h_comp_cond transition_matrix_existence (by positivity)
      _ = 3536 * w ^ 86 * v := by ring
      _ ≤ x ^ 20 * w ^ 200 * v := by
          have h1 : w ^ 86 ≤ w ^ 200 := pow_le_pow_right₀ hw1 (by norm_num)
          have h2 : (3536 : ℝ) ≤ x ^ 20 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 20)
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity)) cons_le_sum_pairs
      _ = x ^ log_scale_factor C A₁ a := by rw [nonvanishing_product_lambda_action_and_filtration]; ring

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds
