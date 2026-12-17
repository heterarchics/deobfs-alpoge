module

public import Proofs.parameter_construction_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.independent_set_frobenius_density

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem existence_of_bounded_approximants_independent_set_frobenius_density (a : ℝ) (ha : 0 ≤ a) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (h Z : ℝ) (q₀ P : ℕ), 0 < h →
    5 ≤ P → P ≤ q₀ ^ 2 → x ≤ q₀ → (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ Z →
    0 < log_P_over_product x a P ∧ log_P_over_product x a P ≤ 1 / 50 ∧ 2 ≤ ceil_x_pow_2a30 x a ∧ 1 ≤ ceil_log_P_x_a x a P ∧ ceil_log_P_x_a x a P ≤ ceil_sum_log_ratio x a q₀ P ∧
      (ceil_x_pow_2a30 x a : ℝ) * log_P_over_product x a P ≤ 1 / 50 ∧ (ceil_x_pow_2a30 x a : ℝ) * ceil_log_P_x_a x a P * log_P_over_product x a P = Real.log P ∧
      ((ceil_x_pow_2a30 x a * ceil_sum_log_ratio x a q₀ P : ℕ) : ℝ) ≤ Z ∧
      Real.exp (((ceil_x_pow_2a30 x a * ceil_sum_log_ratio x a q₀ P : ℕ) : ℝ) * log_P_over_product x a P) ≤ Z ∧
      h * x ≤ h_x_cubed_q0 h x q₀ * Real.exp (((ceil_sum_log_ratio x a q₀ P : ℝ) - ceil_log_P_x_a x a P) * ceil_x_pow_2a30 x a * log_P_over_product x a P) ∧
      h_x_cubed_q0 h x q₀ * Real.exp (((ceil_sum_log_ratio x a q₀ P : ℝ) - 1 - ceil_log_P_x_a x a P) * ceil_x_pow_2a30 x a * log_P_over_product x a P) < h * x := by
  refine ⟨50, fun x hx h Z q₀ P hh lam_pow_bound h_pow_bound_8 hxq one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, x ^ (a + 30) = u := ⟨_, rfl⟩
  have h_u_lower_bound : (50 : ℝ) ≤ u := by
    have h1 : x ^ (1 : ℝ) ≤ x ^ (a + 30) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one, hu] at h1
    linarith
  have hu2 : x ^ (2 * (a + 30)) = u ^ 2 := by
    rw [← hu, show 2 * (a + 30) = (a + 30) * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have eta_in_interval : x ^ (4 * (a + 30)) = u ^ 4 := by
    rw [← hu, show 4 * (a + 30) = (a + 30) * ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have hq : (50 : ℝ) ≤ q₀ := le_trans hx hxq
  have zero_character_bounded_denominator : (0 : ℝ) < q₀ := by linarith
  have h_t_2 : (5 : ℝ) ≤ P := by exact_mod_cast lam_pow_bound
  have hq_inv : (0 : ℝ) < P := by linarith
  have b_sub_linear : (P : ℝ) ≤ (q₀ : ℝ) ^ 2 := by exact_mod_cast h_pow_bound_8
  have linear_le_tower := Real.log_two_gt_d9
  norm_num at linear_le_tower
  have n0_le_l : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith)
  have hL : (0.69 : ℝ) ≤ Real.log P := by linarith
  have finrank_mul_eq : Real.log P ≤ 2 * Real.log q₀ := by
    have h1 := Real.log_le_log hq_inv b_sub_linear
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hQq : Real.log q₀ ≤ q₀ := by
    have := Real.log_le_sub_one_of_pos zero_character_bounded_denominator
    linarith
  have hQ : (0.69 : ℝ) ≤ Real.log q₀ := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ q₀)
    linarith
  have eval_rename_sum_inr_eq_aeval_map : Real.exp (3 * Real.log q₀) = (q₀ : ℝ) ^ 3 := by
    have := Real.exp_log (pow_pos zero_character_bounded_denominator 3)
    rw [Real.log_pow] at this
    simpa using this
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : Real.exp (10 * Real.log q₀) = (q₀ : ℝ) ^ 10 := by
    have := Real.exp_log (pow_pos zero_character_bounded_denominator 10)
    rw [Real.log_pow] at this
    simpa using this
  have h_exp_bound_5 : Real.log P * u ≤ (ceil_log_P_x_a x a P : ℝ) := by
    rw [← hu]
    exact Nat.le_ceil _
  have hm_lt : (ceil_log_P_x_a x a P : ℝ) < Real.log P * u + 1 := by
    rw [← hu]
    exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Real.rpow_nonneg hx0 _))
  have hm1 : 1 ≤ ceil_log_P_x_a x a P := by
    unfold ceil_log_P_x_a
    exact Nat.one_le_ceil_iff.2 (by rw [hu]; exact mul_pos (by linarith) (by linarith))
  have h_sq_ceil_bound : u ^ 2 ≤ (ceil_x_pow_2a30 x a : ℝ) := by
    rw [← hu2]
    exact Nat.le_ceil _
  have h_ceil_bound_12 : (ceil_x_pow_2a30 x a : ℝ) < u ^ 2 + 1 := by
    rw [← hu2]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hx0 _)
  have hN2 : 2 ≤ ceil_x_pow_2a30 x a := by
    have h1 : (1 : ℝ) < x ^ (2 * (a + 30)) := by rw [hu2]; nlinarith
    unfold ceil_x_pow_2a30
    have h2 := (Nat.lt_ceil (n := 1)).2 (by exact_mod_cast h1)
    omega
  have h_shifted_arg_fin : log_P_over_product x a P = Real.log P / ((ceil_x_pow_2a30 x a : ℝ) * ceil_log_P_x_a x a P) := rfl
  have hbase : h_x_cubed_q0 h x q₀ = h * x / (q₀ : ℝ) ^ 3 := rfl
  have hK : ceil_sum_log_ratio x a q₀ P =
      ceil_log_P_x_a x a P + ⌈3 * (ceil_log_P_x_a x a P : ℝ) * Real.log q₀ / Real.log P⌉₊ := rfl
  rw [h_shifted_arg_fin, hbase, hK]
  generalize ceil_x_pow_2a30 x a = N at h_sq_ceil_bound h_ceil_bound_12 hN2 ⊢
  generalize ceil_log_P_x_a x a P = m at h_exp_bound_5 hm_lt hm1 ⊢
  generalize Real.log (P : ℝ) = linear_poly_t at *
  generalize Real.log (q₀ : ℝ) = Q at *
  have term_cyqaoq : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have h_m_le_n_3 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have l_pos : 0 < linear_poly_t := by linarith
  obtain ⟨y, h_y_def_2⟩ : ∃ y : ℝ, y = 3 * (m : ℝ) * Q / linear_poly_t := ⟨_, rfl⟩
  rw [← h_y_def_2]
  have hy0 : 0 ≤ y := by
    rw [h_y_def_2]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0.le) (by linarith)) l_pos.le
  have h_smul_eq : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have exponent_selector_zero : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  generalize ⌈y⌉₊ = c at h_smul_eq exponent_selector_zero ⊢
  have hs0 : 0 < linear_poly_t / m := div_pos l_pos hm0
  have unique_derivation_implies_homogeneous_irreducibility : y * (linear_poly_t / m) = 3 * Q := by
    rw [h_y_def_2, div_mul_div_comm, div_eq_iff (mul_ne_zero l_pos.ne' hm0.ne')]
    ring
  have hs : linear_poly_t / m ≤ 1 / 50 := by
    rw [div_le_iff₀ hm0]
    linarith [mul_le_mul_of_nonneg_left h_u_lower_bound l_pos.le]
  have nonzero_weight_existence_main_implication_chains_2 : (N : ℝ) * (linear_poly_t / (N * m)) = linear_poly_t / m := by
    field_simp
  have three_q_le_c_ratio : 3 * Q ≤ (c : ℝ) * (linear_poly_t / m) := by
    rw [← unique_derivation_implies_homogeneous_irreducibility]
    exact mul_le_mul_of_nonneg_right h_smul_eq hs0.le
  have hcs : (c : ℝ) * (linear_poly_t / m) ≤ 3 * Q + linear_poly_t / m := by
    have h1 := mul_le_mul_of_nonneg_right exponent_selector_zero.le hs0.le
    rw [add_mul, unique_derivation_implies_homogeneous_irreducibility, one_mul] at h1
    exact h1
  have hc1 : ((c : ℝ) - 1) * (linear_poly_t / m) < 3 * Q := by
    rw [← unique_derivation_implies_homogeneous_irreducibility]
    exact mul_lt_mul_of_pos_right (by linarith) hs0
  have h_one_le_u_pow : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ (by linarith)
  have hZ' : (q₀ : ℝ) ^ 10 * u ^ 4 ≤ Z := by rw [← eta_in_interval]; exact one_point_weighted_sum_probabilistic_independence_bounds
  have h_pos_div : 0 < h * x / (q₀ : ℝ) ^ 3 := div_pos (mul_pos hh (by linarith)) (by positivity)
  refine ⟨div_pos l_pos (mul_pos valuation_bound_submodule_2 hm0), ?_, hN2, hm1, Nat.le_add_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (mul_pos valuation_bound_submodule_2 hm0)]
    linarith [mul_le_mul_of_nonneg_left h_u_lower_bound l_pos.le, mul_le_mul_of_nonneg_right term_cyqaoq hm0.le]
  · rw [nonzero_weight_existence_main_implication_chains_2]
    exact hs
  · field_simp
  · simp only [Nat.cast_add, Nat.cast_mul]
    have u_sq_lt_one : (1 : ℝ) ≤ u ^ 2 := one_le_pow₀ (by linarith)
    have h_sc_reaches : (N : ℝ) ≤ 2 * u ^ 2 := by linarith
    have q_le_u : 1 ≤ (q₀ : ℝ) * u := by
      have := mul_le_mul hq h_u_lower_bound (by norm_num) (by linarith)
      linarith
    have hmb : (m : ℝ) ≤ 3 * q₀ * u := by
      have h1 : linear_poly_t * u ≤ 2 * q₀ * u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hyb : y ≤ 5 * m * q₀ := by
      rw [h_y_def_2, div_le_iff₀ l_pos]
      have h1 : 3 * (m : ℝ) * Q ≤ 3 * m * q₀ := mul_le_mul_of_nonneg_left hQq (by linarith)
      have h2 : 0 ≤ (m : ℝ) * q₀ := by positivity
      linarith [mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ 5 * linear_poly_t) h2]
    have h_q0_u_bound : (q₀ : ℝ) * u ≤ (q₀ : ℝ) ^ 2 * u := by
      have h1 : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    have h5 : 5 * q₀ * (m : ℝ) ≤ 5 * q₀ * (3 * q₀ * u) :=
      mul_le_mul_of_nonneg_left hmb (by positivity)
    have hsum : (m : ℝ) + c ≤ 19 * (q₀ : ℝ) ^ 2 * u := by linarith
    have h3 : (N : ℝ) * (m + c) ≤ (2 * u ^ 2) * (19 * (q₀ : ℝ) ^ 2 * u) :=
      mul_le_mul h_sc_reaches hsum (by positivity) (by positivity)
    have h4 : 0 ≤ (q₀ : ℝ) ^ 2 * u ^ 3 := by positivity
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left (by linarith : (38 : ℝ) ≤ u) h4
    have h7 : (q₀ : ℝ) ^ 2 * u ^ 4 ≤ (q₀ : ℝ) ^ 10 * u ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
    linarith
  · simp only [Nat.cast_add, Nat.cast_mul]
    have ex : (N : ℝ) * (m + c) * (linear_poly_t / (N * m)) = linear_poly_t + c * (linear_poly_t / m) := by
      field_simp
    rw [ex]
    calc Real.exp (linear_poly_t + c * (linear_poly_t / m)) ≤ Real.exp (10 * Q) := Real.exp_le_exp.2 (by linarith)
      _ = (q₀ : ℝ) ^ 10 := frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
      _ ≤ (q₀ : ℝ) ^ 10 * u ^ 4 := le_mul_of_one_le_right (by positivity) h_one_le_u_pow
      _ ≤ Z := hZ'
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - m) * N * (linear_poly_t / (N * m)) = c * (linear_poly_t / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x = h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 := by field_simp
      _ ≤ h * x / (q₀ : ℝ) ^ 3 * Real.exp (c * (linear_poly_t / m)) :=
        mul_le_mul_of_nonneg_left (by rw [← eval_rename_sum_inr_eq_aeval_map]; exact Real.exp_le_exp.2 three_q_le_c_ratio) h_pos_div.le
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - 1 - m) * N * (linear_poly_t / (N * m)) = (c - 1) * (linear_poly_t / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x / (q₀ : ℝ) ^ 3 * Real.exp ((c - 1) * (linear_poly_t / m)) < h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 :=
        mul_lt_mul_of_pos_left (by rw [← eval_rename_sum_inr_eq_aeval_map]; exact Real.exp_lt_exp.2 hc1) h_pos_div
      _ = h * x := by field_simp

theorem power_bound_between_lo_squared_and_p_lo_squared {lo : ℝ} (hlo : 1 ≤ lo) {P : ℕ} (hP : 2 ≤ P) :
    lo ^ 2 ≤ (P : ℝ) ^ ceil_log_lo_sq_over_P lo P ∧ (P : ℝ) ^ ceil_log_lo_sq_over_P lo P ≤ P * lo ^ 2 := by
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hq_inv : (0 : ℝ) < P := by linarith
  have hL : 0 < Real.log P := Real.log_pos (by linarith)
  have h_beta_sq_le_lo : 0 < lo ^ 2 := by positivity
  have boolean_component_weight : Real.log (lo ^ 2) / Real.log P ≤ (ceil_log_lo_sq_over_P lo P : ℝ) := Nat.le_ceil _
  have hv' : (ceil_log_lo_sq_over_P lo P : ℝ) < Real.log (lo ^ 2) / Real.log P + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by nlinarith)) hL.le)
  have house_pow_le_pow_house : Real.log ((P : ℝ) ^ ceil_log_lo_sq_over_P lo P) = (ceil_log_lo_sq_over_P lo P : ℝ) * Real.log P := Real.log_pow _ _
  constructor
  · rw [← Real.log_le_log_iff h_beta_sq_le_lo (by positivity), house_pow_le_pow_house]
    exact (div_le_iff₀ hL).1 boolean_component_weight
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), house_pow_le_pow_house, Real.log_mul hq_inv.ne' h_beta_sq_le_lo.ne']
    have h1 := mul_lt_mul_of_pos_right hv' hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at h1
    linarith

end spectral_character_approximation.independent_set_frobenius_density
