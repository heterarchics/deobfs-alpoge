module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section
namespace spectral_character_approximation.prime_sum_bounded_measurable.rational_approximation_error_bounds

theorem log_weighted_sum_cubic_bound {T supported_by_K_only R nb δ S : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ supported_by_K_only) (h_case : supported_by_K_only ^ 10 ≤ T)
    (hR : 1 ≤ R) (hnb : 1 ≤ nb) (gamma_bound_ineq : nb * R ≤ T) (hδ : δ = 1 / T ^ 2)
    (hS : S = nb * (supported_by_K_only * R + 2 * δ)) :
    nb * (supported_by_K_only * R * Real.log (2 * R / δ)) + nb * (supported_by_K_only * S * Real.log (2 * S / δ)) ≤ supported_by_K_only * T ^ 3 := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_delta_nonneg_3 : 0 < δ := by rw [hδ]; positivity
  have hc0 : 0 ≤ supported_by_K_only := by linarith
  have hnab_bound : 0 ≤ nb := by linarith
  have h_nb_le_t : nb ≤ T := by nlinarith
  have h_le_trans_bound : supported_by_K_only ≤ T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_case
  have delta_in_t : δ * T ^ 2 = 1 := by rw [hδ]; field_simp
  have nb_delta_le_one : nb * δ ≤ 1 := by
    have : nb * δ ≤ T * δ := mul_le_mul_of_nonneg_right h_nb_le_t h_delta_nonneg_3.le
    have h2 : T * δ ≤ 1 := by nlinarith
    linarith
  have hRS : R ≤ S := by
    rw [hS]
    have h1 : R ≤ supported_by_K_only * R := by nlinarith
    have h2 : supported_by_K_only * R ≤ nb * (supported_by_K_only * R) := by nlinarith
    nlinarith
  have hS2 : S ≤ 2 * supported_by_K_only * T := by
    rw [hS]
    have h1 : nb * (supported_by_K_only * R) ≤ supported_by_K_only * T := by nlinarith
    nlinarith
  have hS0 : 0 < S := by linarith
  have mul_bound : 1 ≤ 2 * R / δ := by
    rw [le_div_iff₀ h_delta_nonneg_3]
    have : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; nlinarith
    linarith
  have h_log_pow_eq : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by linarith) (div_le_div_of_nonneg_right (by linarith) h_delta_nonneg_3.le)
  have h_log_nonneg_10 : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg mul_bound
  have l_pos : 0 ≤ Real.log (2 * S / δ) := le_trans h_log_nonneg_10 h_log_pow_eq
  have hx : 2 * S / δ ≤ T ^ 5 := by
    rw [div_le_iff₀ h_delta_nonneg_3]
    have h4 : 4 * supported_by_K_only ≤ T ^ 2 := by nlinarith
    have e : T ^ 5 * δ = T ^ 3 := by
      have : T ^ 5 * δ = T ^ 3 * (δ * T ^ 2) := by ring
      rw [this, delta_in_t, mul_one]
    rw [e]
    nlinarith
  have log_five_le_four : Real.log (2 * S / δ) ≤ 5 * Real.log T := by
    have e : 5 * Real.log T = Real.log (T ^ 5) := by rw [Real.log_pow]; norm_num
    rw [e]
    exact Real.log_le_log (by positivity) hx
  have h_sqrt_pos : 0 < √T := Real.sqrt_pos.mpr valuation_subring_integral
  have h_log_abs_norm : Real.log T ≤ 2 * √T := by
    have e : Real.log T = 2 * Real.log √T := by
      rw [Real.log_sqrt valuation_subring_integral.le]; ring
    rw [e]
    have := Real.log_le_sub_one_of_pos h_sqrt_pos
    linarith
  have h_bound_86 : 40 * supported_by_K_only ≤ √T := by
    rw [Real.le_sqrt (by positivity) valuation_subring_integral.le]
    have z_sub_x_ne_zero : (1600 : ℝ) ≤ supported_by_K_only ^ 8 := by
      have : (100 : ℝ) ^ 8 ≤ supported_by_K_only ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
      nlinarith
    have e : supported_by_K_only ^ 10 = supported_by_K_only ^ 2 * supported_by_K_only ^ 8 := by ring
    nlinarith [sq_nonneg supported_by_K_only]
  have field_descent_valuation_2 : Real.log (2 * S / δ) ≤ 10 * √T := by linarith
  have hA : nb * (supported_by_K_only * R * Real.log (2 * R / δ)) ≤ nb * (supported_by_K_only * S * Real.log (2 * S / δ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hRS hc0) h_log_pow_eq h_log_nonneg_10
      (by positivity)) hnab_bound
  have hB : nb * (supported_by_K_only * S * Real.log (2 * S / δ)) ≤ T * (supported_by_K_only * (2 * supported_by_K_only * T) * (10 * √T)) :=
    mul_le_mul h_nb_le_t (mul_le_mul (mul_le_mul_of_nonneg_left hS2 hc0) field_descent_valuation_2 l_pos (by positivity))
      (by positivity) valuation_subring_integral.le
  have h_sqrt_sq : √T * √T = T := Real.mul_self_sqrt valuation_subring_integral.le
  have hC : 2 * (T * (supported_by_K_only * (2 * supported_by_K_only * T) * (10 * √T))) ≤ supported_by_K_only * T ^ 3 := by
    have e : 2 * (T * (supported_by_K_only * (2 * supported_by_K_only * T) * (10 * √T))) = supported_by_K_only * T ^ 2 * ((40 * supported_by_K_only) * √T) := by ring
    rw [e]
    have h1 : (40 * supported_by_K_only) * √T ≤ √T * √T := mul_le_mul_of_nonneg_right h_bound_86 h_sqrt_pos.le
    rw [h_sqrt_sq] at h1
    have : supported_by_K_only * T ^ 2 * ((40 * supported_by_K_only) * √T) ≤ supported_by_K_only * T ^ 2 * T :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  linarith

theorem sqrt_linear_error_bound {T supported_by_K_only ε K nb δ kth_power_subalgebra_galois_action : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ supported_by_K_only) (hε : 0 ≤ ε) (hK : 1 ≤ K)
    (hnab_bound : 0 ≤ nb) (h_nb_le_t : nb ≤ T) (hδ : δ = 1 / T ^ 2) (s_pow_20_pos : 0 ≤ kth_power_subalgebra_galois_action)
    (hS2 : kth_power_subalgebra_galois_action ≤ 2 * (supported_by_K_only + 1) ^ 2 * ε ^ 2 * K + 2 * nb * δ ^ 2) :
    √kth_power_subalgebra_galois_action + nb * δ + 4 * nb * δ ≤ 4 * supported_by_K_only * (ε + 1 / T) * √K := by
  have valuation_subring_integral : 0 < T := by linarith
  set t : ℝ := 1 / T with ht
  have height_of_finite_family_nonneg : 0 < t := by positivity
  have height_eq_one_when_in_ring : t ≤ 1 / 100 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) hT
  have h_delta_le_t : δ = t ^ 2 := by rw [hδ, ht]; ring
  have h_nb_t_bound : nb * t ≤ 1 := by
    rw [ht, mul_one_div, div_le_one valuation_subring_integral]; exact h_nb_le_t
  have hsK : 1 ≤ √K := by rw [Real.one_le_sqrt]; exact hK
  have h_submodule_le_2 : √K ^ 2 = K := Real.sq_sqrt (by linarith)
  have nb_delta_le_one : nb * δ ≤ t := by
    rw [h_delta_le_t]
    have : nb * t ^ 2 = (nb * t) * t := by ring
    rw [this]
    nlinarith
  have h_sq_bound_9 : 2 * nb * δ ^ 2 ≤ 4 * t ^ 2 := by
    rw [h_delta_le_t]
    have e : 2 * nb * (t ^ 2) ^ 2 = 2 * (nb * t) * t ^ 3 := by ring
    rw [e]
    have h3 : t ^ 3 ≤ t ^ 2 := by nlinarith
    nlinarith [pow_pos height_of_finite_family_nonneg 3]
  have hsq : √kth_power_subalgebra_galois_action ≤ 2 * supported_by_K_only * ε * √K + 2 * t := by
    have continuous_on_ball : kth_power_subalgebra_galois_action ≤ (2 * supported_by_K_only * ε * √K + 2 * t) ^ 2 := by
      have e : (2 * supported_by_K_only * ε * √K + 2 * t) ^ 2 =
          4 * supported_by_K_only ^ 2 * ε ^ 2 * √K ^ 2 + 8 * supported_by_K_only * ε * √K * t + 4 * t ^ 2 := by ring
      rw [h_submodule_le_2] at e
      rw [e]
      have h1 : 2 * (supported_by_K_only + 1) ^ 2 * ε ^ 2 * K ≤ 4 * supported_by_K_only ^ 2 * ε ^ 2 * K := by
        have : 2 * (supported_by_K_only + 1) ^ 2 ≤ 4 * supported_by_K_only ^ 2 := by nlinarith
        have h0 : 0 ≤ ε ^ 2 * K := by positivity
        nlinarith
      have h2 : 0 ≤ 8 * supported_by_K_only * ε * √K * t := by positivity
      linarith
    calc √kth_power_subalgebra_galois_action ≤ √((2 * supported_by_K_only * ε * √K + 2 * t) ^ 2) := Real.sqrt_le_sqrt continuous_on_ball
      _ = 2 * supported_by_K_only * ε * √K + 2 * t := Real.sqrt_sq (by positivity)
  have hfin : 2 * supported_by_K_only * ε * √K + 7 * t ≤ 4 * supported_by_K_only * (ε + t) * √K := by
    have e : 4 * supported_by_K_only * (ε + t) * √K = 4 * supported_by_K_only * ε * √K + 4 * supported_by_K_only * √K * t := by ring
    rw [e]
    have h1 : 0 ≤ 2 * supported_by_K_only * ε * √K := by positivity
    have h2 : 7 * t ≤ 4 * supported_by_K_only * √K * t := by
      have : (7 : ℝ) ≤ 4 * supported_by_K_only * √K := by nlinarith
      nlinarith
    linarith
  linarith

end spectral_character_approximation.prime_sum_bounded_measurable.rational_approximation_error_bounds
