module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses

structure Base (T h Y witt_vector_root_data Θ η s c K : ℝ) (n : ℕ) : Prop where
  sc_T_lower_bound : 100 ≤ T
  s_eq_t_pow : s = T ^ (1 / 100000 : ℝ)
  t_pow_le_h : T ^ 100 ≤ h
  h_y_bound : h * T ≤ Y
  h_lower_bound_31 : 100 ≤ witt_vector_root_data
  w_le_theta : witt_vector_root_data ≤ Θ
  theta_pow_bound_2 : Θ ^ 100 ≤ s
  cn : c * Real.log (h * T) ≤ n
  param_b_n_k_product : n * Real.log Y ≤ witt_vector_root_data
  c_ge_1000 : 4 * K ^ 2 + 100 ≤ c
  k_lower_bound_2 : 1 ≤ K
  h_threshold_8 : 2 ≤ n
  h_eta_pos_4 : 0 < η
  eta_pow_le_one : η * witt_vector_root_data ^ 100 ≤ 1
  h_t_pow_neg_half_le_eta : T ^ (-(1 / 2 : ℝ)) ≤ η

namespace Base

variable {T h Y witt_vector_root_data Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y witt_vector_root_data Θ η s c K n)
include b

theorem base_T_strictly_positive : 0 < T := by linarith [b.sc_T_lower_bound]

theorem h_at_least_one : 1 ≤ h := by
  have := b.sc_T_lower_bound
  have h1 : (1 : ℝ) ≤ T ^ 100 := one_le_pow₀ (by linarith)
  linarith [b.t_pow_le_h]

theorem base_T_leq_h : T ≤ h :=
  le_trans (le_self_pow₀ (by linarith [b.sc_T_lower_bound]) (by norm_num)) b.t_pow_le_h

theorem base_log_T_at_least_one : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le b.base_T_strictly_positive]; linarith [Real.exp_one_lt_d9, b.sc_T_lower_bound]

theorem base_hT_positive : 0 < h * T := mul_pos (by linarith [b.h_at_least_one]) b.base_T_strictly_positive

theorem base_log_T_leq_log_hT : Real.log T ≤ Real.log (h * T) :=
  Real.log_le_log b.base_T_strictly_positive (by nlinarith [b.h_at_least_one, b.sc_T_lower_bound])

theorem base_log_h_leq_log_hT : Real.log h ≤ Real.log (h * T) :=
  Real.log_le_log (by linarith [b.h_at_least_one]) (by nlinarith [b.h_at_least_one, b.sc_T_lower_bound])

theorem log_hT_le_log_Y : Real.log (h * T) ≤ Real.log Y := Real.log_le_log b.base_hT_positive b.h_y_bound

theorem k_le_c : K ≤ c := by nlinarith [b.c_ge_1000, b.k_lower_bound_2]

theorem hundred_le_c : 100 ≤ c := by nlinarith [b.c_ge_1000]

theorem c_logT_le_n : c * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_left b.base_log_T_leq_log_hT (by linarith [b.hundred_le_c])) b.cn

theorem n_le_two_en : (n : ℝ) ≤ witt_vector_root_data := by
  have h1 : 1 ≤ Real.log Y := le_trans b.base_log_T_at_least_one (b.base_log_T_leq_log_hT.trans b.log_hT_le_log_Y)
  nlinarith [b.param_b_n_k_product, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

theorem log_hT_le_n : Real.log (h * T) ≤ n := by
  have h1 : 1 ≤ Real.log (h * T) := b.base_log_T_at_least_one.trans b.base_log_T_leq_log_hT
  nlinarith [b.cn, b.hundred_le_c, mul_le_mul_of_nonneg_right b.hundred_le_c (by linarith : (0 : ℝ) ≤ Real.log (h * T))]

theorem c_le_bound : c ≤ witt_vector_root_data := by
  have h1 : 1 ≤ Real.log (h * T) := b.base_log_T_at_least_one.trans b.base_log_T_leq_log_hT
  nlinarith [b.cn, b.n_le_two_en, mul_le_mul_of_nonneg_left h1 (by linarith [b.hundred_le_c] : (0 : ℝ) ≤ c)]

theorem hundred_logT_le_n : 100 * Real.log T ≤ n := by
  nlinarith [b.c_logT_le_n, mul_le_mul_of_nonneg_right b.hundred_le_c (by linarith [b.base_log_T_at_least_one] : (0 : ℝ) ≤ Real.log T)]

theorem K_logT_le_n : K * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_right b.k_le_c (by linarith [b.base_log_T_at_least_one])) b.c_logT_le_n

theorem log_T_le_bound : Real.log T ≤ witt_vector_root_data := by nlinarith [b.hundred_logT_le_n, b.n_le_two_en, b.base_log_T_at_least_one]

theorem log_hT_le_bound : Real.log (h * T) ≤ witt_vector_root_data := b.log_hT_le_n.trans b.n_le_two_en

theorem hundred_le_Theta : 100 ≤ Θ := le_trans b.h_lower_bound_31 b.w_le_theta

theorem Theta_pow_le_s {k : ℕ} (hk : k ≤ 100) : Θ ^ k ≤ s :=
  le_trans (pow_le_pow_right₀ (by linarith [b.hundred_le_Theta]) hk) b.theta_pow_bound_2

theorem hundred_le_s : 100 ≤ s := le_trans b.hundred_le_Theta ((pow_one Θ).symm.le.trans (b.Theta_pow_le_s (by norm_num)))

theorem s_pow_eq_T_pow (k : ℕ) : s ^ k = T ^ ((k : ℝ) * (1 / 100000)) := by
  rw [b.s_eq_t_pow, ← Real.rpow_natCast, ← Real.rpow_mul b.base_T_strictly_positive.le, mul_comm]

theorem hundred_s_le_s_pow {k : ℕ} (hk : 2 ≤ k) : 100 * s ≤ s ^ k := by
  have := b.hundred_le_s
  calc 100 * s ≤ s * s := by nlinarith
    _ = s ^ 2 := by ring
    _ ≤ s ^ k := pow_le_pow_right₀ (by linarith) hk

theorem s_le_s_pow_k {k : ℕ} (hk : 1 ≤ k) : s ≤ s ^ k := le_self_pow₀ (by linarith [b.hundred_le_s]) (by omega)

theorem T_eq_s_pow : T = s ^ 100000 := by rw [b.s_pow_eq_T_pow]; norm_num

theorem s_leq_T : s ≤ T := by rw [b.T_eq_s_pow]; exact b.s_le_s_pow_k (by norm_num)

theorem power_le_two_pow_N {a : ℝ} {m : ℕ} (ha : a * Real.log T ≤ m * Real.log 2) : T ^ a ≤ (2 : ℝ) ^ m := by
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos b.base_T_strictly_positive a) (by positivity), Real.log_rpow b.base_T_strictly_positive,
    Real.log_pow]
  exact ha

theorem T_pow_k_le_two_pow_2n {k : ℕ} (hk : (k : ℝ) ≤ c) : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
  rw [← Real.rpow_natCast]
  refine b.power_le_two_pow_N ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast
  nlinarith [b.c_logT_le_n, mul_le_mul_of_nonneg_right hk (by linarith [b.base_log_T_at_least_one] : (0 : ℝ) ≤ Real.log T),
    mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)]

end Base

namespace Base

variable {T h Y witt_vector_root_data Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y witt_vector_root_data Θ η s c K n)
include b

theorem K_leq_Theta : K ≤ Θ := b.k_le_c.trans (b.c_le_bound.trans b.w_le_theta)

theorem T_neg_half_eq_s_inv : T ^ (-(1 / 2 : ℝ)) = (s ^ 50000)⁻¹ := by
  rw [Real.rpow_neg b.base_T_strictly_positive.le, b.s_pow_eq_T_pow]; norm_num

theorem s_inv_leq_sqrt_eta : (s ^ 25000)⁻¹ ≤ Real.sqrt η := by
  have h1 : ((s ^ 25000)⁻¹) ^ 2 ≤ η := by
    have := b.h_t_pow_neg_half_le_eta
    rw [b.T_neg_half_eq_s_inv] at this
    calc ((s ^ 25000)⁻¹) ^ 2 = (s ^ 50000)⁻¹ := by rw [inv_pow, ← pow_mul]
      _ ≤ η := this
  calc (s ^ 25000)⁻¹ = Real.sqrt (((s ^ 25000)⁻¹) ^ 2) := by
        rw [Real.sqrt_sq (by have := b.hundred_le_s; positivity)]
    _ ≤ Real.sqrt η := Real.sqrt_le_sqrt h1

theorem eta_leq_one : η ≤ 1 := by
  have h1 : (1 : ℝ) ≤ witt_vector_root_data ^ 100 := one_le_pow₀ (by linarith [b.h_lower_bound_31])
  nlinarith [b.eta_pow_le_one, b.h_eta_pos_4]

theorem eta_leq_sqrt_eta : η ≤ Real.sqrt η := by
  have h := b.eta_leq_one
  have h0 := b.h_eta_pos_4
  calc η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
    _ ≤ Real.sqrt η * 1 := by
        gcongr
        exact Real.sqrt_le_one.mpr h
    _ = Real.sqrt η := mul_one _

theorem x_T_neg_half_le_sqrt_eta_div_100 {x : ℝ} (hx : x ≤ K * Θ ^ 2) : x * T ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt η / 100 := by
  rw [b.T_neg_half_eq_s_inv]
  have hs := b.hundred_le_s
  have hΘ := b.hundred_le_Theta
  have hK := b.K_leq_Theta
  have h1 : 100 * (K * Θ ^ 2) ≤ s ^ 25000 := by
    calc 100 * (K * Θ ^ 2) ≤ Θ * (Θ * Θ ^ 2) := by
          have hK0 : 0 ≤ K := by linarith [b.k_lower_bound_2]
          have h2 : 0 ≤ Θ ^ 2 := sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right hK h2, mul_nonneg hK0 h2]
      _ = Θ ^ 4 := by ring
      _ ≤ s := b.Theta_pow_le_s (by norm_num)
      _ ≤ s ^ 25000 := b.s_le_s_pow_k (by norm_num)
  have hpos : 0 < s ^ 25000 := by positivity
  have e : (s ^ 50000)⁻¹ = (s ^ 25000)⁻¹ * (s ^ 25000)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  rw [e]
  have hsq := b.s_inv_leq_sqrt_eta
  have hinv : 0 ≤ (s ^ 25000)⁻¹ := by positivity
  by_cases hx0 : x ≤ 0
  · have : x * ((s ^ 25000)⁻¹ * (s ^ 25000)⁻¹) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 (by positivity)
    have : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
    linarith
  push_neg at hx0
  have h2 : x * (s ^ 25000)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
  calc x * ((s ^ 25000)⁻¹ * (s ^ 25000)⁻¹) = (x * (s ^ 25000)⁻¹) * (s ^ 25000)⁻¹ := by ring
    _ ≤ (1 / 100) * Real.sqrt η := by gcongr
    _ = Real.sqrt η / 100 := by ring

theorem K_eta_w_le_sqrt_eta_div_100 : K * η * witt_vector_root_data ≤ Real.sqrt η / 100 := by
  have h0 := b.h_eta_pos_4
  have h_diff_in_ideal_2 := b.h_lower_bound_31
  have hK : K ≤ witt_vector_root_data := b.k_le_c.trans b.c_le_bound
  have hq : Real.sqrt η * witt_vector_root_data ^ 50 ≤ 1 := by
    have h1 : (Real.sqrt η * witt_vector_root_data ^ 50) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt h0.le, ← pow_mul]; exact b.eta_pow_le_one
    nlinarith [sq_nonneg (Real.sqrt η * witt_vector_root_data ^ 50 - 1), Real.sqrt_nonneg η, pow_pos (by linarith : (0:ℝ) < witt_vector_root_data) 50]
  have h3 : 100 * K * witt_vector_root_data ≤ witt_vector_root_data ^ 50 := by
    calc 100 * K * witt_vector_root_data ≤ witt_vector_root_data * witt_vector_root_data * witt_vector_root_data := by
          have hK0 : 0 ≤ K := by linarith [b.k_lower_bound_2]
          nlinarith [mul_le_mul h_diff_in_ideal_2 hK (by linarith) (by linarith)]
      _ = witt_vector_root_data ^ 3 := by ring
      _ ≤ witt_vector_root_data ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hsq : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have e : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
  have h4 : 100 * K * witt_vector_root_data * Real.sqrt η ≤ 1 := by nlinarith
  calc K * η * witt_vector_root_data = (100 * K * witt_vector_root_data * Real.sqrt η) * Real.sqrt η / 100 := by linear_combination (K * witt_vector_root_data) * e
    _ ≤ 1 * Real.sqrt η / 100 := by gcongr
    _ = Real.sqrt η / 100 := by ring

theorem K_e_le_sqrt_eta_div_100 {bilinear_vanishing_main_implication e : ℝ} (h_sub_ne_zero : Θ ^ 100 * bilinear_vanishing_main_implication ≤ η) (he : e ≤ bilinear_vanishing_main_implication) (he0 : 0 ≤ e) : K * e ≤ Real.sqrt η / 100 := by
  have hK := b.K_leq_Theta
  have hΘ := b.hundred_le_Theta
  have h1 : 100 * K ≤ Θ ^ 100 := by
    calc 100 * K ≤ Θ * Θ := by nlinarith [b.k_lower_bound_2]
      _ = Θ ^ 2 := by ring
      _ ≤ Θ ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : 100 * K * e ≤ η := by
    calc 100 * K * e ≤ Θ ^ 100 * bilinear_vanishing_main_implication := mul_le_mul h1 he he0 (by positivity)
      _ ≤ η := h_sub_ne_zero
  linarith [b.eta_leq_sqrt_eta]

theorem T_inv_leq_T_neg_half : T⁻¹ ≤ T ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [b.sc_T_lower_bound]) (by norm_num)

end Base

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses
