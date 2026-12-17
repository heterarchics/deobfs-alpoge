module
public import Proofs.base_hypotheses_log_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses
namespace Base

variable {T h Y witt_vector_root_data Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y witt_vector_root_data Θ η s c K n)
include b

theorem t_pow_one_thousandth_eq_s_pow_hundred : T ^ (1 / 1000 : ℝ) = s ^ 100 := by rw [b.s_pow_eq_T_pow]; norm_num
theorem t_pow_one_two_thousandth_eq_s_pow_fifty : T ^ (1 / 2000 : ℝ) = s ^ 50 := by rw [b.s_pow_eq_T_pow]; norm_num
theorem t_pow_one_four_thousandth_eq_s_pow_twenty_five : T ^ (1 / 4000 : ℝ) = s ^ 25 := by rw [b.s_pow_eq_T_pow]; norm_num

theorem beta_T_bounds {U z M' : ℝ} (extension_defect : T ^ (1 / 1000 : ℝ) / 32 ≤ U) (threshold_bound_indexing_construction : U ≤ T ^ (1 / 1000 : ℝ) / 2)
    (hz : z ≤ witt_vector_root_data) (hM' : M' ≤ Θ) :
    3 * (n : ℝ) * Real.log Y ≤ T ^ (1 / 2000 : ℝ) ∧ U + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      z + 20 * Real.log T + T ^ (1 / 2000 : ℝ) ≤ U ∧ Real.log h ≤ T ^ (1 / 4000 : ℝ) ∧
      3 * (n : ℝ) * Real.log Y + 2 * T ^ (1 / 4000 : ℝ) + 40 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      M' ≤ T ^ (1 / 100000 : ℝ) ∧ 3 * (n : ℝ) * Real.log Y ≤ witt_vector_root_data ^ 2 := by
  rw [b.t_pow_one_thousandth_eq_s_pow_hundred] at extension_defect threshold_bound_indexing_construction ⊢
  rw [b.t_pow_one_two_thousandth_eq_s_pow_fifty, b.t_pow_one_four_thousandth_eq_s_pow_twenty_five, ← b.s_eq_t_pow]
  have h_sep := b.param_b_n_k_product
  have hL := b.log_T_le_bound
  have h_diff_in_ideal_2 := b.h_lower_bound_31
  have b_field := b.w_le_theta
  have mf_height_exponent_bound : Θ ^ 2 ≤ s := b.Theta_pow_le_s (by norm_num)
  have h_defect_lower_bound : Θ ^ 1 ≤ s := b.Theta_pow_le_s (by norm_num)
  have hs := b.hundred_le_s
  have scaled_lambda_le : s ≤ s ^ 50 := b.s_le_s_pow_k (by norm_num)
  have linear_bound_sq : s ≤ s ^ 25 := b.s_le_s_pow_k (by norm_num)
  have h_t_eq : s ^ 100 = s ^ 50 * s ^ 50 := by ring
  have power_split_ring : s ^ 100 = s ^ 25 * s ^ 75 := by ring
  have hundred_s_le_pow : 100 * s ≤ s ^ 75 := b.hundred_s_le_s_pow (by norm_num)
  have h_hundred_s_le_pow : 100 * s ≤ s ^ 50 := b.hundred_s_le_s_pow (by norm_num)
  have hsq : 43 * Θ ≤ s := by nlinarith
  have hlh : Real.log h ≤ witt_vector_root_data := b.base_log_h_leq_log_hT.trans b.log_hT_le_bound
  have p1 : 100 * s ^ 50 ≤ s ^ 100 := by rw [h_t_eq]; nlinarith
  have p2 : 100 * s ^ 25 ≤ s ^ 100 := by rw [power_split_ring]; nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem at_power {R o rr r M z matrix_growth_condition_closure ρ : ℝ} (r_nonneg : 0 ≤ R) (h_poly_eval_zero_2 : R ≤ Θ) (h_o_nonneg : 0 ≤ o) (h_eq_image : o ≤ 1) (h_threshold_count_nonneg : 0 ≤ rr)
    (h_r_le_r_prime : rr ≤ witt_vector_root_data) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hM1 : 1 ≤ M) (h_card_bound_59 : M ≤ Θ) (norm_nonneg_z : 0 ≤ z) (hz : z ≤ witt_vector_root_data)
    (h_span_insert : |matrix_growth_condition_closure| ≤ K) (hρ : ρ = rr + 2 * r) :
    matrix_growth_condition_closure * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + matrix_growth_condition_closure * Real.sqrt (rr + 1) * (o + 1) ≤
        12 * K * Θ ^ 4 ∧
      matrix_growth_condition_closure * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) ≤ T ∧ 1 ≤ ρ ∧ ρ ≤ 3 * Θ := by
  have h_diff_in_ideal_2 := b.h_lower_bound_31
  have b_field := b.w_le_theta
  have hΘ := b.hundred_le_Theta
  have hL := b.log_T_le_bound
  have complexification_tensor_lift := b.base_log_T_at_least_one
  have hn := b.n_le_two_en
  have hK := b.k_lower_bound_2
  have h_k_leq_theta := b.K_leq_Theta
  have term_vyzblb : Real.sqrt (M * z + 1) ≤ M * z + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ M) norm_nonneg_z]
  have h_norm_sq_bound_9 : Real.sqrt (rr + 1) ≤ rr + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h_m_le_z : M * z ≤ Θ * Θ := mul_le_mul h_card_bound_59 (hz.trans b_field) norm_nonneg_z (by linarith)
  have hP0 : 0 ≤ R + 1 + Real.sqrt (M * z + 1) * Real.log T := by positivity
  have hP : R + 1 + Real.sqrt (M * z + 1) * Real.log T ≤ 4 * Θ ^ 3 := by
    have h1 : Real.sqrt (M * z + 1) * Real.log T ≤ (Θ * Θ + 1) * Θ :=
      mul_le_mul (term_vyzblb.trans (by linarith)) (hL.trans b_field) (by linarith) (by positivity)
    nlinarith
  have h_log_height_nonneg_2 : 0 ≤ Real.sqrt (rr + 1) * (o + 1) := by positivity
  have hQ : Real.sqrt (rr + 1) * (o + 1) ≤ 4 * Θ := by
    have := mul_le_mul (h_norm_sq_bound_9.trans (by linarith : rr + 1 ≤ 2 * Θ)) (by linarith : o + 1 ≤ 2) (by linarith)
      (by linarith)
    linarith
  have norm_inv_two_real_le_one : rr + 1 ≤ 2 * Θ := by linarith
  have rho_cont_diff : 1 ≤ ρ := by rw [hρ]; linarith
  have rho_existence : ρ ≤ 3 * Θ := by
    rw [hρ]; have : (r : ℝ) ≤ witt_vector_root_data := hrn.trans hn
    linarith
  have hX := mul_le_mul hP norm_inv_two_real_le_one (by linarith) (by positivity)
  have h_growth_le_k : matrix_growth_condition_closure ≤ K := (le_abs_self matrix_growth_condition_closure).trans h_span_insert
  refine ⟨?_, ?_, rho_cont_diff, rho_existence⟩
  · have e1 : matrix_growth_condition_closure * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + matrix_growth_condition_closure * Real.sqrt (rr + 1) * (o + 1) =
        matrix_growth_condition_closure * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) := by ring
    rw [e1]
    have h0 : 0 ≤ (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1) := by
      positivity
    calc matrix_growth_condition_closure * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1))
        ≤ K * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) :=
          mul_le_mul_of_nonneg_right h_growth_le_k h0
      _ ≤ K * (4 * Θ ^ 3 * (2 * Θ) + 4 * Θ) := by gcongr
      _ ≤ 12 * K * Θ ^ 4 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ Θ) (by norm_num : 1 ≤ 4)]
  · have e1 : matrix_growth_condition_closure * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) =
        matrix_growth_condition_closure * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := by ring
    rw [e1]
    have h0 : 0 ≤ ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)) := by positivity
    have reduction_coordinate_height_dichotomy : Θ ^ 7 ≤ T := (b.Theta_pow_le_s (by norm_num)).trans b.s_leq_T
    calc matrix_growth_condition_closure * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)))
        ≤ K * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := mul_le_mul_of_nonneg_right h_growth_le_k h0
      _ ≤ Θ * (3 * Θ * (4 * Θ ^ 3 * (2 * Θ))) := by gcongr
      _ = 24 * Θ ^ 6 := by ring
      _ ≤ Θ ^ 7 := by nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 6]
      _ ≤ T := reduction_coordinate_height_dichotomy

theorem val_le_p_mul_val {A ρ : ℝ} (rho_cont_diff : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (hA : A ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 2) :
    (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 ∧ (⌈A⌉₊ : ℝ) ≤ h * T := by
  have hh := b.h_at_least_one
  have hK := b.k_lower_bound_2
  have h_k_leq_theta := b.K_leq_Theta
  have hΘ := b.hundred_le_Theta
  have h1 : (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 := by
    rcases le_or_gt A 0 with h_poly_coeff_nonneg | h_poly_coeff_nonneg
    · rw [Nat.ceil_eq_zero.mpr h_poly_coeff_nonneg]; push_cast
      have h0 : 0 ≤ h * ρ * (K * Θ ^ 4) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by positivity))
      nlinarith
    · linarith [Nat.ceil_lt_add_one h_poly_coeff_nonneg.le]
  refine ⟨h1, h1.trans ?_⟩
  have h7 : Θ ^ 7 ≤ T := (b.Theta_pow_le_s (by norm_num)).trans b.s_leq_T
  have h2 : 7 / 5 * ρ * (12 * K * Θ ^ 4) + 3 ≤ Θ ^ 7 := by
    have : 7 / 5 * ρ * (12 * K * Θ ^ 4) ≤ 7 / 5 * (3 * Θ) * (12 * Θ * Θ ^ 4) := by gcongr
    have h_weight : Θ ^ 7 = Θ * Θ ^ 6 := by ring
    have reduction_coordinate_height_dichotomy : 1 ≤ Θ ^ 6 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hΘ (by positivity : (0:ℝ) ≤ Θ ^ 6)]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h7) (by linarith : (0:ℝ) ≤ h)]

end Base

namespace Base

variable {T h Y witt_vector_root_data Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y witt_vector_root_data Θ η s c K n)
include b

theorem rho_rr_D_cubic_bound {ρ rr D : ℝ} (rho_cont_diff : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (h_threshold_count_nonneg : 0 ≤ rr) (h_r_le_r_prime : rr ≤ witt_vector_root_data) (hD0 : 0 ≤ D)
    (hD : D ≤ h * Θ) : ρ * (rr + 1) ^ 2 * D ≤ h * T ^ 2 / 10 ^ 10 := by
  have hΘ := b.hundred_le_Theta
  have b_field := b.w_le_theta
  have hh := b.h_at_least_one
  have norm_inv_two_real_le_one : rr + 1 ≤ 2 * Θ := by linarith [b.h_lower_bound_31]
  have h1 : ρ * (rr + 1) ^ 2 ≤ 12 * Θ ^ 3 := by
    calc ρ * (rr + 1) ^ 2 ≤ (3 * Θ) * (2 * Θ) ^ 2 := by gcongr
      _ = 12 * Θ ^ 3 := by ring
  have eval_sum_result : Θ ^ 10 ≤ T := (b.Theta_pow_le_s (by norm_num)).trans b.s_leq_T
  have reduction_coordinate_height_dichotomy : (10 : ℝ) ^ 10 * 12 ≤ Θ ^ 6 := by
    calc (10 : ℝ) ^ 10 * 12 ≤ 100 ^ 6 := by norm_num
      _ ≤ Θ ^ 6 := by gcongr
  have h2 : 12 * Θ ^ 4 * 10 ^ 10 ≤ T ^ 2 := by
    have e : Θ ^ 10 = Θ ^ 4 * Θ ^ 6 := by ring
    have h3 : Θ ^ 10 * Θ ^ 10 ≤ T * T := mul_le_mul eval_sum_result eval_sum_result (by positivity) (by linarith [b.sc_T_lower_bound])
    have h4 : 12 * Θ ^ 4 * 10 ^ 10 ≤ Θ ^ 10 := by
      rw [e]; nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 4]
    have h5 : Θ ^ 10 ≤ Θ ^ 10 * Θ ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    nlinarith
  have h0 : 0 ≤ ρ * (rr + 1) ^ 2 := by positivity
  calc ρ * (rr + 1) ^ 2 * D ≤ 12 * Θ ^ 3 * (h * Θ) := mul_le_mul h1 hD hD0 (by positivity)
    _ = h * (12 * Θ ^ 4 * 10 ^ 10) / 10 ^ 10 := by ring
    _ ≤ h * T ^ 2 / 10 ^ 10 := by gcongr

theorem bound_by_t_to_the_one_thousandth {z : ℝ} (hz : z ≤ witt_vector_root_data) :
    z ≤ T ^ (1 / 1000 : ℝ) ∧ z + 2 * (n : ℝ) * Real.log 2 ≤ T ^ (1 / 1000 : ℝ) := by
  rw [b.t_pow_one_thousandth_eq_s_pow_hundred]
  have hn := b.n_le_two_en
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_last_bound_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hΘ := b.hundred_le_Theta
  have b_field := b.w_le_theta
  have h2 : Θ ^ 2 ≤ s := b.Theta_pow_le_s (by norm_num)
  have lam_ge_hundred : s ≤ s ^ 100 := b.s_le_s_pow_k (by norm_num)
  have hn2 : 2 * (n : ℝ) * Real.log 2 ≤ 2 * witt_vector_root_data := by
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)
    linarith
  constructor <;> nlinarith

theorem t_pow_C_le_two_pow_E {C : ℝ} {E : ℕ} (hC : |C| ≤ K) (hE : 2 * n ≤ E) : T ^ C ≤ (2 : ℝ) ^ E := by
  refine b.power_le_two_pow_N ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h_k_exists_2 : (2 * n : ℝ) ≤ E := by exact_mod_cast hE
  have h1 : C * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C).trans hC) (by linarith [b.base_log_T_at_least_one])
  have h2 := mul_le_mul h_k_exists_2 hl (by norm_num) (by positivity)
  linarith [b.K_logT_le_n]

theorem product_bound_by_t_powers {M' z : ℝ} (h_m_prime_ne_zero : 0 ≤ M') (hM' : M' ≤ Θ) (norm_nonneg_z : 0 ≤ z) (hz : z ≤ witt_vector_root_data) :
    M' * z ≤ T ^ (1 / 1000 : ℝ) ∧ M' * z ≤ T ^ (1 / 2000 : ℝ) := by
  rw [b.t_pow_one_thousandth_eq_s_pow_hundred, b.t_pow_one_two_thousandth_eq_s_pow_fifty]
  have h1 : M' * z ≤ Θ * Θ := mul_le_mul hM' (hz.trans b.w_le_theta) norm_nonneg_z (by linarith [b.hundred_le_Theta])
  have h2 : Θ ^ 2 ≤ s := b.Theta_pow_le_s (by norm_num)
  have e : Θ ^ 2 = Θ * Θ := by ring
  exact ⟨by nlinarith [b.s_le_s_pow_k (k := 100) (by norm_num)], by nlinarith [b.s_le_s_pow_k (k := 50) (by norm_num)]⟩

end Base

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses
