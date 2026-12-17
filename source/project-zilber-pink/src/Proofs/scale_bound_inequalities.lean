module
public import Proofs.modular_assignment_setup

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.power_scale_inequalities

def finsupp_of_fin_function (c : ℕ) : ℕ := 10 ^ 6 * (c + 1) ^ 2

theorem scale_bound_at_least_one (c : ℕ) : 1 ≤ finsupp_of_fin_function c := by
  unfold finsupp_of_fin_function; nlinarith [Nat.zero_le c]

theorem m_leq_scale_bound_sq (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1) ^ 2) : m ≤ finsupp_of_fin_function c :=
  hm.trans (Nat.mul_le_mul_right _ hA)

theorem m_leq_scale_bound_lin (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1)) : m ≤ finsupp_of_fin_function c :=
  m_leq_scale_bound_sq c hA (hm.trans (Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.le_mul_self _)))

theorem hundred_T2_le_T9 {T : ℝ} (hT : 2 ≤ T) : 100 * T ^ 2 ≤ T ^ 9 := by
  have h7 : (100 : ℝ) ≤ T ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 7)
  calc 100 * T ^ 2 ≤ T ^ 7 * T ^ 2 := by gcongr
    _ = T ^ 9 := by ring

theorem scaled_norm_le_one {T : ℝ} (hT : 2 ≤ T) (K : ℕ) : (100 * T ^ 2) ^ K ≤ T ^ (9 * K) := by
  rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (hundred_T2_le_T9 hT) K

theorem power_monotonicity_mixed {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) {m k l : ℕ} (hyx : y ≤ x ^ m) (h : m * k ≤ l) :
    y ^ k ≤ x ^ l :=
  (pow_le_pow_left₀ hy hyx k).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hx h)

theorem two_xm_le_xk {x : ℝ} (hx : 2 ≤ x) {m k : ℕ} (h : m + 1 ≤ k) : 2 * x ^ m ≤ x ^ k := by
  calc 2 * x ^ m ≤ x * x ^ m := by gcongr
    _ = x ^ (m + 1) := by ring
    _ ≤ x ^ k := pow_le_pow_right₀ (by linarith) h

structure matrix_step_function_data_structure (c : ℕ) (T lam lo hi S : ℝ) : Prop where
  two_le : 2 ≤ T
  pow_le : T ^ finsupp_of_fin_function c ≤ lam
  lo_bound_2 : 0.96 * lam < lo
  h_lo_lt_hi : lo < hi
  hi_lt : hi < 1.09 * lam
  lambda_bounded_by_D : lam ≤ Real.exp T
  scale : S = (100 * T ^ 2) ^ (c + 1)

namespace matrix_step_function_data_structure

variable {c : ℕ} {T lam lo hi S : ℝ} (h : matrix_step_function_data_structure c T lam lo hi S)
include h

theorem T_at_least_one_parameter_bound_chain : 1 ≤ T := by linarith [h.two_le]

theorem t_le_lam : T ≤ lam := by
  have := pow_le_pow_right₀ h.T_at_least_one_parameter_bound_chain (scale_bound_at_least_one c)
  rw [pow_one] at this
  exact this.trans h.pow_le

theorem two_le_lam : 2 ≤ lam := h.two_le.trans h.t_le_lam

theorem lo_pos_and_le_upper : 0 < lo := by linarith [h.lo_bound_2, h.two_le_lam]

theorem one_le_lo : 1 ≤ lo := by linarith [h.lo_bound_2, h.two_le_lam]

theorem one_le_hi : 1 ≤ hi := by linarith [h.one_le_lo, h.h_lo_lt_hi]

theorem hi_le_two_lam : hi ≤ 2 * lam := by linarith [h.hi_lt, h.two_le_lam]

theorem hi_le_lam_sq : hi ≤ lam ^ 2 := by nlinarith [h.hi_le_two_lam, h.two_le_lam]

theorem hi_lt_two_lo : hi < 2 * lo := by linarith [h.hi_lt, h.lo_bound_2, h.two_le_lam]

theorem s_le_t_pow : S ≤ T ^ (9 * (c + 1)) := h.scale ▸ scaled_norm_le_one h.two_le _

theorem hundred_t_sq_le_s : 100 * T ^ 2 ≤ S := by
  rw [h.scale]; exact le_self_pow₀ (by nlinarith [h.two_le]) (by omega)

theorem S_at_least_1 : 1 ≤ S := by nlinarith [h.hundred_t_sq_le_s, h.two_le]

theorem t_le_s : T ≤ S := by nlinarith [h.hundred_t_sq_le_s, h.two_le]

theorem s_le_lam_pow : S ≤ lam ^ (9 * (c + 1)) :=
  h.s_le_t_pow.trans (pow_le_pow_left₀ (by linarith [h.two_le]) h.t_le_lam _)

theorem hi_s_le_lam_pow : hi * S ≤ lam ^ (9 * (c + 1) + 2) := by
  rw [pow_add, mul_comm]
  exact mul_le_mul h.s_le_lam_pow h.hi_le_lam_sq (by linarith [h.one_le_hi]) (pow_nonneg (by linarith [h.two_le_lam]) _)

theorem one_le_hi_s : 1 ≤ hi * S := by nlinarith [h.one_le_hi, h.S_at_least_1]

theorem lam_le_lam_pow_c : lam ≤ lam ^ finsupp_of_fin_function c :=
  le_self_pow₀ (by linarith [h.two_le_lam]) (by have := scale_bound_at_least_one c; omega)

theorem power_product_le_lambda_scaled_exponent : ((hi * S) ^ 50) ^ 1000 ≤ lam ^ finsupp_of_fin_function c := by
  rw [← pow_mul]
  exact power_monotonicity_mixed (by linarith [h.two_le_lam]) (by linarith [h.one_le_hi_s]) h.hi_s_le_lam_pow
    (m_leq_scale_bound_sq c (A := 550000) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem S_pow_50_le_hi_S_pow_50 : S ^ 50 ≤ (hi * S) ^ 50 :=
  pow_le_pow_left₀ (by linarith [h.S_at_least_1]) (by nlinarith [h.one_le_hi, h.S_at_least_1]) 50

theorem S_pow_c_le_T_pow_c : S ^ c ≤ T ^ finsupp_of_fin_function c :=
  power_monotonicity_mixed h.T_at_least_one_parameter_bound_chain (by linarith [h.S_at_least_1]) h.s_le_t_pow (m_leq_scale_bound_sq c (A := 9) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem ceiling_sigma_exp_bound : (S * hi / lo) ^ c ≤ lo := by
  have h1 : S * hi / lo ≤ 2 * S := by
    rw [div_le_iff₀ h.lo_pos_and_le_upper]
    nlinarith [mul_le_mul_of_nonneg_left h.hi_lt_two_lo.le (by linarith [h.S_at_least_1] : (0 : ℝ) ≤ S)]
  have h_cd_positive : (0 : ℝ) ≤ T ^ (9 * (c + 1)) := pow_nonneg (by linarith [h.two_le]) _
  have h2 : 2 * S ≤ T ^ (9 * (c + 1) + 1) := by
    rw [pow_succ]; nlinarith [h.s_le_t_pow, h.two_le]
  have h0 : 0 ≤ S * hi / lo :=
    div_nonneg (mul_nonneg (by linarith [h.S_at_least_1]) (by linarith [h.one_le_hi])) h.lo_pos_and_le_upper.le
  have h3 : (S * hi / lo) ^ c ≤ T ^ ((9 * (c + 1) + 1) * c) :=
    power_monotonicity_mixed h.T_at_least_one_parameter_bound_chain h0 (h1.trans h2) le_rfl
  have h4 : 2 * T ^ ((9 * (c + 1) + 1) * c) ≤ T ^ finsupp_of_fin_function c :=
    two_xm_le_xk h.two_le (m_leq_scale_bound_sq c (A := 10) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith [h.lo_bound_2, h.pow_le, h.two_le_lam]

theorem two_hi_S_pow_c_le_lam_pow_c : 2 * (hi * S) ^ c ≤ lam ^ finsupp_of_fin_function c := by
  have h1 : (hi * S) ^ c ≤ lam ^ ((9 * (c + 1) + 2) * c) :=
    power_monotonicity_mixed (by linarith [h.two_le_lam]) (by linarith [h.one_le_hi_s]) h.hi_s_le_lam_pow le_rfl
  have h2 : 2 * lam ^ ((9 * (c + 1) + 2) * c) ≤ lam ^ finsupp_of_fin_function c :=
    two_xm_le_xk h.two_le_lam (m_leq_scale_bound_sq c (A := 11) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith

theorem hi_S_pow_c_le_lam_pow_c : (hi * S) ^ c ≤ lam ^ finsupp_of_fin_function c := by
  have := h.two_hi_S_pow_c_le_lam_pow_c
  have : 0 ≤ (hi * S) ^ c := pow_nonneg (by linarith [h.one_le_hi_s]) c
  linarith

theorem four_S_pow_20_le_lam_pow_c : 4 * S ^ 20 ≤ lam ^ finsupp_of_fin_function c := by
  have h1 : S ^ 20 ≤ T ^ (9 * (c + 1) * 20) :=
    power_monotonicity_mixed h.T_at_least_one_parameter_bound_chain (by linarith [h.S_at_least_1]) h.s_le_t_pow le_rfl
  have h4 : (4 : ℝ) ≤ T ^ 2 := by nlinarith [h.two_le]
  have h2 : 4 * S ^ 20 ≤ T ^ (9 * (c + 1) * 20 + 2) := by
    rw [pow_add, mul_comm]
    exact mul_le_mul h1 h4 (by norm_num) (pow_nonneg (by linarith [h.two_le]) _)
  have h3 : T ^ (9 * (c + 1) * 20 + 2) ≤ T ^ finsupp_of_fin_function c :=
    pow_le_pow_right₀ h.T_at_least_one_parameter_bound_chain (m_leq_scale_bound_lin c (A := 182) (by norm_num) (by omega))
  linarith [h.pow_le, h.lam_le_lam_pow_c]

theorem S_cubed_plus_one_le_T_pow_c : S ^ 3 + 1 ≤ T ^ finsupp_of_fin_function c := by
  have h1 : S ^ 3 ≤ T ^ (9 * (c + 1) * 3) :=
    power_monotonicity_mixed h.T_at_least_one_parameter_bound_chain (by linarith [h.S_at_least_1]) h.s_le_t_pow le_rfl
  have h0 : 1 ≤ S ^ 3 := one_le_pow₀ h.S_at_least_1
  have h2 : 2 * T ^ (9 * (c + 1) * 3) ≤ T ^ finsupp_of_fin_function c :=
    two_xm_le_xk h.two_le (m_leq_scale_bound_lin c (A := 28) (by norm_num) (by omega))
  linarith

theorem hundred_T_sq_pow_c_le_S : (100 * T ^ 2) ^ c ≤ S := by
  rw [h.scale]; exact pow_le_pow_right₀ (by nlinarith [h.two_le]) (by omega)

theorem log_bound_by_G_seventh : hi * (100 * T ^ 2) ^ c + S ^ 30 ≤ lam * T ^ finsupp_of_fin_function c := by
  have h1 : S ^ 30 ≤ T ^ (9 * (c + 1) * 30) :=
    power_monotonicity_mixed h.T_at_least_one_parameter_bound_chain (by linarith [h.S_at_least_1]) h.s_le_t_pow le_rfl
  have h2 : 2 * T ^ (9 * (c + 1) * 30) ≤ T ^ finsupp_of_fin_function c :=
    two_xm_le_xk h.two_le (m_leq_scale_bound_lin c (A := 271) (by norm_num) (by omega))
  have h_self_pow : S ≤ S ^ 30 := le_self_pow₀ h.S_at_least_1 (by norm_num)
  have hS0 : 0 ≤ S ^ 30 := by positivity
  have a1 : hi * (100 * T ^ 2) ^ c ≤ hi * S ^ 30 :=
    mul_le_mul_of_nonneg_left (h.hundred_T_sq_pow_c_le_S.trans h_self_pow) (by linarith [h.one_le_hi])
  have a2 : hi * S ^ 30 ≤ 1.09 * lam * S ^ 30 := mul_le_mul_of_nonneg_right h.hi_lt.le hS0
  have a3 : lam * (2 * S ^ 30) ≤ lam * T ^ finsupp_of_fin_function c :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.two_le_lam])
  nlinarith [h.two_le_lam]

theorem hi_times_hundred_T_sq_pow_c_le_hi_S_pow_50 : hi * (100 * T ^ 2) ^ c ≤ (hi * S) ^ 50 :=
  (mul_le_mul_of_nonneg_left h.hundred_T_sq_pow_c_le_S (by linarith [h.one_le_hi])).trans
    (le_self_pow₀ h.one_le_hi_s (by norm_num))

theorem log_lam_le_T : Real.log lam ≤ T :=
  (Real.log_le_iff_le_exp (by linarith [h.two_le_lam])).2 h.lambda_bounded_by_D

theorem ten_pow_5_le_T : 10 ^ 5 ≤ T := by
  have h2 : (2 : ℝ) ^ finsupp_of_fin_function c ≤ lam := (pow_le_pow_left₀ (by norm_num) h.two_le _).trans h.pow_le
  have h3 : (finsupp_of_fin_function c : ℝ) * Real.log 2 ≤ Real.log lam := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
  have h4 : (10 : ℝ) ^ 6 ≤ finsupp_of_fin_function c := by
    have : 10 ^ 6 ≤ finsupp_of_fin_function c := m_leq_scale_bound_sq c le_rfl (Nat.le_mul_of_pos_right _ (by positivity))
    exact_mod_cast this
  have h5 := Real.log_two_gt_d9
  have reduction_coordinate_height_dichotomy : (10 : ℝ) ^ 6 * 0.6931471803 ≤ (finsupp_of_fin_function c : ℝ) * Real.log 2 :=
    mul_le_mul h4 h5.le (by norm_num) (by positivity)
  linarith [h.log_lam_le_T]

theorem log_hi_S_pow_50_le_S : Real.log ((hi * S) ^ 50) ≤ S := by
  have field_descent_to_polynomial := h.ten_pow_5_le_T
  have hS := h.hundred_t_sq_le_s
  rw [Real.log_pow, Real.log_mul (by linarith [h.one_le_hi]) (by linarith [h.S_at_least_1])]
  have h1 : Real.log hi ≤ 1 + T := by
    have e : Real.log hi ≤ Real.log (2 * lam) := Real.log_le_log (by linarith [h.one_le_hi]) h.hi_le_two_lam
    rw [Real.log_mul (by norm_num) (by linarith [h.two_le_lam])] at e
    linarith [h.log_lam_le_T, Real.log_two_lt_d9]
  have hSp : 0 < S := by linarith [h.S_at_least_1]
  have h2 : Real.log S ≤ 2 * Real.sqrt S := by
    have e := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hSp)
    rw [Real.log_sqrt hSp.le] at e
    linarith
  have h3 : (200 : ℝ) ≤ Real.sqrt S := by
    rw [Real.le_sqrt (by norm_num) hSp.le]; nlinarith
  have h4 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hSp.le
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (Real.sqrt_nonneg S), mul_nonneg (sub_nonneg.2 field_descent_to_polynomial) (by linarith : (0 : ℝ) ≤ T)]

theorem bound_N_times_T_inv : Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S ≤ 1 / (4 * T) := by
  have field_descent_to_polynomial := h.ten_pow_5_le_T
  have hS := h.hundred_t_sq_le_s
  have valuation_subring_integral : 0 < T := by linarith
  have a : 1 / S ≤ (100 * T ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ (by positivity) hS
  have b : Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) ≤ 1 / (5 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (1 / (5 * T)) ^ 2 = 4 * (100 * T ^ 2)⁻¹ := by field_simp; ring
    rw [e]
    have : (0 : ℝ) ≤ (100 * T ^ 2)⁻¹ := by positivity
    linarith
  have c' : 1 / S ≤ 1 / (20 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have e : 1 / (5 * T) + 1 / (20 * T) = 1 / (4 * T) := by field_simp; ring
  linarith

theorem sqrt_three_tau_power_bound : 4 * sqrt_three_tau_power_plus_tau_h (2 * (T ^ 4)⁻¹) T ≤ 1 / (2 * T) := by
  have field_descent_to_polynomial := h.ten_pow_5_le_T
  have valuation_subring_integral : 0 < T := by linarith
  unfold sqrt_three_tau_power_plus_tau_h
  have r : (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ 2 * (T ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
      calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul valuation_subring_integral.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  have k : Real.sqrt (3 * (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + 2 * (T ^ 4)⁻¹ * T) ≤ 1 / (8 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have g_inverse_lipschitz : 2 * (T ^ 4)⁻¹ * T = 2 * (T ^ 3)⁻¹ := by field_simp
    have eventually_property_c_at_top : (1 / (8 * T)) ^ 2 = 8 * (T ^ 3)⁻¹ * (T / 512) := by field_simp; ring
    rw [g_inverse_lipschitz, eventually_property_c_at_top]
    have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ T / 512 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have h7 : (0 : ℝ) ≤ (T ^ 3)⁻¹ := by positivity
    nlinarith
  have e : 4 * (1 / (8 * T)) = 1 / (2 * T) := by field_simp; ring
  linarith

theorem le_inv_T_pow4 : delta_i S ≤ (T ^ 4)⁻¹ := by
  unfold delta_i
  rw [inv_pow]
  have valuation_subring_integral : 0 < T := by linarith [h.two_le]
  refine inv_anti₀ (by positivity) ?_
  calc T ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ valuation_subring_integral.le h.t_le_s 4
    _ ≤ S ^ 20 := pow_le_pow_right₀ h.S_at_least_1 (by norm_num)

theorem inv_T_pow4_le_one_fourth : (T ^ 4)⁻¹ ≤ 1 / 4 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  have := pow_le_pow_left₀ (by norm_num) h.two_le 4
  linarith

theorem inv_T_pow_c_le_inv_S_pow_c : (T ^ finsupp_of_fin_function c)⁻¹ ≤ (S ^ c)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith [h.S_at_least_1]) c) h.S_pow_c_le_T_pow_c

end matrix_step_function_data_structure

end additive_combinatorics_sieve.power_scale_inequalities
