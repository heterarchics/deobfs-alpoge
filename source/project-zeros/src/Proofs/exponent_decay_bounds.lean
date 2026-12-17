module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace spectral_character_approximation.Base.nonempty_existence_refined.exponent_log_decay_bounds

theorem power_inequality_inversion {Θ T : ℝ} {c k p : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hk : 0 < k) (hp : k * p ≤ c) :
    Θ ^ p ≤ T ^ ((k : ℝ)⁻¹) := by
  have h0 : 0 ≤ Θ ^ p := pow_nonneg (by linarith) _
  have h1 : (Θ ^ p) ^ k ≤ T := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hΘ (by rw [Nat.mul_comm]; exact hp)).trans hT
  calc Θ ^ p = ((Θ ^ p) ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0 (by omega)).symm
    _ ≤ T ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg h0 _) h1 (by positivity)

theorem log_T_bound_by_T_power {T : ℝ} (hT : 0 < T) (hs : (100 : ℝ) ^ 10 ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹)) :
    30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20 := by
  have hsq : T ^ (1 / 1000 : ℝ) = (T ^ (((2000 : ℕ) : ℝ)⁻¹)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  have hl : Real.log T ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) / ((2000 : ℕ) : ℝ)⁻¹ :=
    Real.log_le_rpow_div hT.le (by norm_num)
  have hs0 : (0 : ℝ) ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg hT.le _
  rw [hsq]
  generalize T ^ (((2000 : ℕ) : ℝ)⁻¹) = s at hl hs0 hs
  rw [div_inv_eq_mul] at hl
  norm_num at hl
  nlinarith [mul_le_mul_of_nonneg_right hs hs0]

theorem negative_exponent_bound {T Θ A : ℝ} (hT : 0 < T) (hΘ : 100 ≤ Θ)
    (hp : Θ ^ (⌈A⌉₊ + 1) ≤ T ^ (((19683 : ℕ) : ℝ)⁻¹)) : T ^ (-((1 / 3 : ℝ) ^ 9)) ≤ Θ ^ (-A) / 100 := by
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have hA : Θ ^ (A + 1) ≤ Θ ^ (⌈A⌉₊ + 1) := by
    rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound; push_cast; linarith [Nat.le_ceil A]
  have e1 : T ^ (((19683 : ℕ) : ℝ)⁻¹) = T ^ ((1 / 3 : ℝ) ^ 9) := by norm_num
  have e2 : (Θ ^ (A + 1))⁻¹ ≤ Θ ^ (-A) / 100 := by
    rw [Real.rpow_add h_cast_nonneg_4, Real.rpow_one, Real.rpow_neg h_cast_nonneg_4.le, mul_inv]
    have hpa : (0 : ℝ) < (Θ ^ A)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos h_cast_nonneg_4 _)
    have hti : Θ⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_le_div_iff₀ h_cast_nonneg_4 (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_left hti hpa.le
    linarith
  rw [Real.rpow_neg hT.le]
  refine le_trans ?_ e2
  exact inv_anti₀ (Real.rpow_pos_of_pos h_cast_nonneg_4 _) (by rw [← e1]; exact hA.trans hp)

theorem linear_times_power_decay {type_c : ℕ} {Θ A : ℝ} (hΘ : 100 ≤ Θ) (h_proportionality : (type_c : ℝ) ≤ Θ) :
    (type_c : ℝ) * Θ ^ (-(A + 2)) ≤ Θ ^ (-A) / 100 := by
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have e : Θ ^ (-(A + 2)) = Θ ^ (-A) / Θ ^ 2 := by
    rw [show -(A + 2) = -A - 2 by ring, Real.rpow_sub h_cast_nonneg_4, Real.rpow_two]
  rw [e]
  have hpos : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_cast_nonneg_4 _
  have lam_ge_hundred : (type_c : ℝ) * 100 ≤ Θ ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) type_c]
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left lam_ge_hundred hpos.le]

theorem product_expression_bounds {cover_data_lift_frame_transfer n κ triangular_number_shifted : ℕ} {ϖ h Θ T : ℝ} (hΘ : 100 ≤ Θ) (h_cover_le_theta : (cover_data_lift_frame_transfer : ℝ) ≤ Θ) (n_le_theta : (n : ℝ) ≤ Θ)
    (kappa_le_theta : (κ : ℝ) ≤ Θ) (h_exists_2 : 1 ≤ (κ : ℝ) * n) (term_cyqaoq : 1 ≤ (triangular_number_shifted : ℝ)) (log_bound_26 : Real.log triangular_number_shifted ≤ Θ)
    (h_varpi_ne_zero : 0 ≤ ϖ) (hϖ : ϖ ≤ h) (hT : Θ ^ 10 ≤ T) :
    0 ≤ (cover_data_lift_frame_transfer : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log triangular_number_shifted + cover_data_lift_frame_transfer * n + cover_data_lift_frame_transfer * Real.log (κ * n))) ∧
      (cover_data_lift_frame_transfer : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log triangular_number_shifted + cover_data_lift_frame_transfer * n + cover_data_lift_frame_transfer * Real.log (κ * n))) ≤ h * T / 4 := by
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have h_log_nonneg_20 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg h_exists_2
  have log_nonneg_9 : 0 ≤ Real.log (triangular_number_shifted : ℝ) := Real.log_nonneg term_cyqaoq
  have h_log_bound_90 : Real.log ((κ : ℝ) * n) ≤ Θ ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < κ * n by linarith)
    have : (κ : ℝ) * n ≤ Θ * Θ := mul_le_mul kappa_le_theta n_le_theta (by positivity) (by linarith)
    nlinarith
  have l_pos : 0 ≤ Real.log (triangular_number_shifted : ℝ) + (cover_data_lift_frame_transfer : ℝ) * n + cover_data_lift_frame_transfer * Real.log ((κ : ℝ) * n) :=
    add_nonneg (add_nonneg log_nonneg_9 (by positivity)) (mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_20)
  have hL : Real.log (triangular_number_shifted : ℝ) + (cover_data_lift_frame_transfer : ℝ) * n + cover_data_lift_frame_transfer * Real.log ((κ : ℝ) * n) ≤ 3 * Θ ^ 3 := by
    have a1 : (cover_data_lift_frame_transfer : ℝ) * n ≤ Θ * Θ := mul_le_mul h_cover_le_theta n_le_theta (by positivity) (by linarith)
    have a2 : (cover_data_lift_frame_transfer : ℝ) * Real.log ((κ : ℝ) * n) ≤ Θ * Θ ^ 2 := mul_le_mul h_cover_le_theta h_log_bound_90 h_log_nonneg_20 (by linarith)
    have choice_2_aI1_n1_le_k0_2T : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    have choice_a_n1_bound : Θ ≤ Θ ^ 2 := by nlinarith
    nlinarith
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (by positivity) l_pos), ?_⟩
  have hn2 : (n : ℝ) + 1 ≤ 2 * Θ := by linarith
  have e1 : (cover_data_lift_frame_transfer : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log triangular_number_shifted + cover_data_lift_frame_transfer * n + cover_data_lift_frame_transfer * Real.log (κ * n)))
      ≤ Θ * h * Θ ^ 2 * (Θ * (2 * Θ) * (3 * Θ ^ 3)) := by
    have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
    have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := le_trans h_varpi_ne_zero hϖ
    gcongr
  have h_sq_le_pow4 : (24 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have e2 : 24 * Θ ^ 8 ≤ T := by
    have eval_sum_result : Θ ^ 2 * Θ ^ 8 = Θ ^ 10 := by ring
    nlinarith [mul_le_mul_of_nonneg_right h_sq_le_pow4 (show (0 : ℝ) ≤ Θ ^ 8 by positivity)]
  have eval_rename_sum_inr_eq_aeval_map : Θ * h * Θ ^ 2 * (Θ * (2 * Θ) * (3 * Θ ^ 3)) = h * (6 * Θ ^ 8) := by ring
  have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_left e2 (show (0 : ℝ) ≤ h by linarith)
  linarith

theorem weighted_sum_upper_bound_exponent_log_decay_bounds {cover_data_lift_frame_transfer n κ triangular_number_shifted : ℕ} {ϖ h idempotent_decomposition_properties t₁ t₂ t₃ t₄ : ℝ} (hn : 1 ≤ (n : ℝ)) (hκ : 1 ≤ (κ : ℝ))
    (term_cyqaoq : 1 ≤ (triangular_number_shifted : ℝ)) (hh : 1 ≤ h) (hϖ : ϖ ≤ h)
    (h₁ : 0 ≤ t₁) (h₁' : t₁ * 100 ≤ h) (h₂ : 0 ≤ t₂) (h₂' : t₂ * 100 ≤ h) (h₃ : 0 ≤ t₃)
    (h₃' : t₃ * 100 ≤ h) (h₄ : 0 ≤ t₄) (witness_9 : t₄ * 100 ≤ h) (solution_bundle_eq : (cover_data_lift_frame_transfer : ℝ) * (cover_data_lift_frame_transfer + 1) + 1 ≤ idempotent_decomposition_properties) :
    5 * ((5 * (n : ℝ))⁻¹ * ((cover_data_lift_frame_transfer : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log triangular_number_shifted + cover_data_lift_frame_transfer * n + cover_data_lift_frame_transfer * Real.log (κ * n))) + t₁)
        + t₂) + t₃ + t₄
      ≤ idempotent_decomposition_properties * h * (κ * (n + 1)) * n * (Real.log triangular_number_shifted + n + Real.log (κ * n)) := by
  have quadratic_form_real_part_nonnegativity : (n : ℝ) ≠ 0 := by linarith
  have h_exists_2 : 1 ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hκ hn
  have h_log_nonneg_20 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg h_exists_2
  have log_nonneg_9 : 0 ≤ Real.log (triangular_number_shifted : ℝ) := Real.log_nonneg term_cyqaoq
  have hB1 : 1 ≤ Real.log (triangular_number_shifted : ℝ) + n + Real.log ((κ : ℝ) * n) := by linarith
  have one_le_kappa_n : (1 : ℝ) ≤ κ * (n + 1) := one_le_mul_of_one_le_of_one_le hκ (by linarith)
  have h_q_plus_one_bound : (1 : ℝ) ≤ κ * (n + 1) * n * (Real.log triangular_number_shifted + n + Real.log (κ * n)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_kappa_n hn) hB1
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = h * (κ * (n + 1)) * n * (Real.log triangular_number_shifted + n + Real.log (κ * n)) := ⟨_, rfl⟩
  have h_nonvanishing_9 : h ≤ P := by
    have := mul_le_mul_of_nonneg_left h_q_plus_one_bound (show (0 : ℝ) ≤ h by linarith)
    rw [hP]; linarith
  have h_log_le_4 : Real.log (triangular_number_shifted : ℝ) + cover_data_lift_frame_transfer * n + cover_data_lift_frame_transfer * Real.log ((κ : ℝ) * n)
      ≤ (cover_data_lift_frame_transfer + 1) * (Real.log triangular_number_shifted + n + Real.log (κ * n)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) cover_data_lift_frame_transfer) log_nonneg_9]
  have e1 : 5 * ((5 * (n : ℝ))⁻¹ * ((cover_data_lift_frame_transfer : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log triangular_number_shifted + cover_data_lift_frame_transfer * n + cover_data_lift_frame_transfer * Real.log (κ * n)))
        + t₁) + t₂) + t₃ + t₄
      = (cover_data_lift_frame_transfer : ℝ) * ϖ * n * (κ * (n + 1) * (Real.log triangular_number_shifted + cover_data_lift_frame_transfer * n + cover_data_lift_frame_transfer * Real.log (κ * n)))
        + ((n : ℝ)⁻¹ * t₁ + 5 * t₂ + t₃ + t₄) := by
    field_simp
    ring
  rw [e1]
  have e2 : (cover_data_lift_frame_transfer : ℝ) * ϖ * n * (κ * (n + 1) * (Real.log triangular_number_shifted + cover_data_lift_frame_transfer * n + cover_data_lift_frame_transfer * Real.log (κ * n)))
      ≤ cover_data_lift_frame_transfer * (cover_data_lift_frame_transfer + 1) * P := by
    have l_pos : 0 ≤ Real.log (triangular_number_shifted : ℝ) + (cover_data_lift_frame_transfer : ℝ) * n + cover_data_lift_frame_transfer * Real.log ((κ : ℝ) * n) :=
      add_nonneg (add_nonneg log_nonneg_9 (by positivity)) (mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_20)
    calc _ ≤ (cover_data_lift_frame_transfer : ℝ) * h * n * (κ * (n + 1) * ((cover_data_lift_frame_transfer + 1) * (Real.log triangular_number_shifted + n + Real.log (κ * n)))) := by
          gcongr
      _ = _ := by rw [hP]; ring
  have h_inv_n_in_v : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have eval_rename_sum_inr_eq_aeval_map : (n : ℝ)⁻¹ * t₁ + 5 * t₂ + t₃ + t₄ ≤ P := by
    have := mul_le_of_le_one_left h₁ h_inv_n_in_v
    linarith
  have hP0 : 0 ≤ P := by linarith
  calc _ ≤ cover_data_lift_frame_transfer * (cover_data_lift_frame_transfer + 1) * P + P := add_le_add e2 eval_rename_sum_inr_eq_aeval_map
    _ = ((cover_data_lift_frame_transfer : ℝ) * (cover_data_lift_frame_transfer + 1) + 1) * P := by ring
    _ ≤ idempotent_decomposition_properties * P := mul_le_mul_of_nonneg_right solution_bundle_eq hP0
    _ = _ := by rw [hP]; ring

theorem log_product_bound_by_power {pair_zmod_function_space n κ triangular_number_shifted : ℕ} {Θ S : ℝ} (hΘ : 100 ≤ Θ) (hC : (pair_zmod_function_space : ℝ) + 1 ≤ Θ) (n_le_theta : (n : ℝ) ≤ Θ)
    (kappa_le_theta : (κ : ℝ) ≤ Θ) (hn : 1 ≤ (n : ℝ)) (hκ : 1 ≤ (κ : ℝ)) (term_cyqaoq : 1 ≤ (triangular_number_shifted : ℝ)) (log_bound_26 : Real.log triangular_number_shifted ≤ Θ)
    (hS : Θ ^ 6 ≤ S) :
    (κ * (n + 1) : ℝ) * Real.log (2 * ((triangular_number_shifted : ℝ) * (pair_zmod_function_space : ℝ) ^ n * ((κ : ℝ) * n) ^ pair_zmod_function_space) + 1) ≤ S := by
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have h_exists_2 : 1 ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hκ hn
  have h_pos_6 : (0 : ℝ) < triangular_number_shifted := by linarith
  have valuation_compat_3 : (0 : ℝ) < (pair_zmod_function_space : ℝ) + 1 := by positivity
  have h_kappa_pos : (0 : ℝ) < (κ : ℝ) * n := by linarith
  have hB' : (triangular_number_shifted : ℝ) * (pair_zmod_function_space : ℝ) ^ n * ((κ : ℝ) * n) ^ pair_zmod_function_space ≤ (triangular_number_shifted : ℝ) * ((pair_zmod_function_space : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ pair_zmod_function_space := by
    gcongr; linarith
  have h_b'_bound : 1 ≤ (triangular_number_shifted : ℝ) * ((pair_zmod_function_space : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ pair_zmod_function_space :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le term_cyqaoq (one_le_pow₀ (by linarith)))
      (one_le_pow₀ h_exists_2)
  have hB0 : 0 ≤ (triangular_number_shifted : ℝ) * (pair_zmod_function_space : ℝ) ^ n * ((κ : ℝ) * n) ^ pair_zmod_function_space := by positivity
  have h_log_nonneg_26 : Real.log (2 * ((triangular_number_shifted : ℝ) * (pair_zmod_function_space : ℝ) ^ n * ((κ : ℝ) * n) ^ pair_zmod_function_space) + 1)
      ≤ Real.log (3 * ((triangular_number_shifted : ℝ) * ((pair_zmod_function_space : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ pair_zmod_function_space)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h_log_two_nonneg : Real.log (3 * ((triangular_number_shifted : ℝ) * ((pair_zmod_function_space : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ pair_zmod_function_space))
      = Real.log 3 + Real.log triangular_number_shifted + n * Real.log ((pair_zmod_function_space : ℝ) + 1) + pair_zmod_function_space * Real.log ((κ : ℝ) * n) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul h_pos_6.ne' (by positivity), Real.log_pow, Real.log_pow]
    ring
  rw [h_log_two_nonneg] at h_log_nonneg_26
  have choice_H_pi_plus_terms_le_2T : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h_c_bound : Real.log ((pair_zmod_function_space : ℝ) + 1) ≤ Θ := by
    have := Real.log_le_sub_one_of_pos valuation_compat_3; linarith
  have h_kappa_le_g : Real.log ((κ : ℝ) * n) ≤ Θ ^ 2 := by
    have := Real.log_le_sub_one_of_pos h_kappa_pos
    have : (κ : ℝ) * n ≤ Θ * Θ := mul_le_mul kappa_le_theta n_le_theta (by positivity) (by linarith)
    nlinarith
  have h_log_nonneg_25 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg h_exists_2
  have a1 : (n : ℝ) * Real.log ((pair_zmod_function_space : ℝ) + 1) ≤ Θ * Θ :=
    mul_le_mul n_le_theta h_c_bound (Real.log_nonneg (by linarith)) (by linarith)
  have a2 : (pair_zmod_function_space : ℝ) * Real.log ((κ : ℝ) * n) ≤ Θ * Θ ^ 2 := mul_le_mul (by linarith) h_kappa_le_g h_log_nonneg_25 (by linarith)
  have choice_2_aI1_n1_le_k0_2T : Θ ≤ Θ ^ 2 := by nlinarith
  have choice_a_n1_bound : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have hsum : Real.log (2 * ((triangular_number_shifted : ℝ) * (pair_zmod_function_space : ℝ) ^ n * ((κ : ℝ) * n) ^ pair_zmod_function_space) + 1) ≤ 4 * Θ ^ 3 := by nlinarith
  have hd : (κ * (n + 1) : ℝ) ≤ 2 * Θ ^ 2 := by nlinarith
  have h_last_bound_3 : 0 ≤ Real.log (2 * ((triangular_number_shifted : ℝ) * (pair_zmod_function_space : ℝ) ^ n * ((κ : ℝ) * n) ^ pair_zmod_function_space) + 1) := Real.log_nonneg (by linarith)
  have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ Θ by linarith) (pow_nonneg (by linarith : (0 : ℝ) ≤ Θ) 5)
  calc (κ * (n + 1) : ℝ) * Real.log (2 * ((triangular_number_shifted : ℝ) * (pair_zmod_function_space : ℝ) ^ n * ((κ : ℝ) * n) ^ pair_zmod_function_space) + 1)
      ≤ (2 * Θ ^ 2) * (4 * Θ ^ 3) := mul_le_mul hd hsum h_last_bound_3 (by positivity)
    _ ≤ Θ ^ 6 := by nlinarith
    _ ≤ S := hS

end spectral_character_approximation.Base.nonempty_existence_refined.exponent_log_decay_bounds
