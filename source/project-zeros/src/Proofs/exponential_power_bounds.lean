module

public import Proofs.diophantine_sieve_data

@[expose] public section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.power_and_exponential_bounds

theorem theta_pow_le_T_pow_r {Θ T a : ℝ} {c K : ℕ} (hΘ : 1 ≤ Θ) (hc : Θ ^ c ≤ T) (ha : 0 ≤ a)
    (hK : (K : ℝ) ≤ a * c) : Θ ^ K ≤ T ^ a := by
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  calc Θ ^ K = Θ ^ (K : ℝ) := (Real.rpow_natCast Θ K).symm
    _ ≤ Θ ^ ((c : ℝ) * a) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)
    _ = (Θ ^ (c : ℝ)) ^ a := Real.rpow_mul h_cast_nonneg_4 _ _
    _ = (Θ ^ c) ^ a := by rw [Real.rpow_natCast]
    _ ≤ T ^ a := Real.rpow_le_rpow (by positivity) hc ha

theorem bound_N_times_T_inv {Θ T x : ℝ} (hΘ : 100 ≤ Θ) (hT : 1 ≤ T) (h_theta_pow_bound_2 : Θ ^ 228 ≤ T ^ (3 / 20 : ℝ))
    (hx : x ≤ Θ ^ 227 * T ^ (-(13 / 20 : ℝ)) + 3 * Θ ^ 226 * T ^ (-(9 / 10 : ℝ))) :
    x ≤ T ^ (-(1 / 2 : ℝ)) := by
  have valuation_subring_integral : 0 < T := by linarith
  have e1 : T ^ (-(13 / 20 : ℝ)) = T ^ (-(1 / 2 : ℝ)) * (T ^ (3 / 20 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral]; norm_num
  have e2 : T ^ (-(9 / 10 : ℝ)) = T ^ (-(1 / 2 : ℝ)) * (T ^ (2 / 5 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral]; norm_num
  have hB : Θ ^ 228 ≤ T ^ (2 / 5 : ℝ) :=
    h_theta_pow_bound_2.trans (Real.rpow_le_rpow_of_exponent_le hT (by norm_num))
  have hA : 0 < T ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos valuation_subring_integral _
  have hP : 0 < Θ ^ 226 := by positivity
  have hP' : 0 < Θ ^ 227 := by positivity
  have h1 : Θ ^ 227 * (T ^ (3 / 20 : ℝ))⁻¹ ≤ 1 / 100 := by
    have hpos : 0 < T ^ (3 / 20 : ℝ) := Real.rpow_pos_of_pos valuation_subring_integral _
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    have e : Θ ^ 228 = Θ ^ 227 * Θ := pow_succ Θ 227
    nlinarith [mul_le_mul_of_nonneg_left hΘ hP'.le]
  have h2 : 3 * Θ ^ 226 * (T ^ (2 / 5 : ℝ))⁻¹ ≤ 1 / 100 := by
    have hpos : 0 < T ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos valuation_subring_integral _
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    have e : Θ ^ 228 = Θ ^ 226 * (Θ * Θ) := by ring
    have theta_le_theta_sq : 10000 ≤ Θ * Θ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left theta_le_theta_sq hP.le]
  calc x ≤ _ := hx
    _ = T ^ (-(1 / 2 : ℝ)) * (Θ ^ 227 * (T ^ (3 / 20 : ℝ))⁻¹ + 3 * Θ ^ 226 * (T ^ (2 / 5 : ℝ))⁻¹) := by
        rw [e1, e2]; ring
    _ ≤ T ^ (-(1 / 2 : ℝ)) * 1 := by gcongr; linarith
    _ = _ := mul_one _

theorem ceil_log_squared_bounds {Θ : ℝ} (hΘ : 2 ≤ Θ) :
    ((⌈Θ ^ 450⌉₊ : ℕ) : ℝ) ≤ Θ ^ 451 ∧ Real.sqrt ((⌈Θ ^ 450⌉₊ : ℕ) : ℝ) ≤ Θ ^ 226 := by
  have h0 : 0 ≤ Θ ^ 450 := by positivity
  have h1 : (1 : ℝ) ≤ Θ ^ 450 := one_le_pow₀ (by linarith)
  have hc : ((⌈Θ ^ 450⌉₊ : ℕ) : ℝ) ≤ Θ ^ 451 := by
    have := Nat.ceil_lt_add_one h0
    have e : Θ ^ 451 = Θ ^ 450 * Θ := pow_succ Θ 450
    nlinarith
  refine ⟨hc, ?_⟩
  have h_theta_pow_le_sq : Θ ^ 451 ≤ (Θ ^ 226) ^ 2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  calc Real.sqrt ((⌈Θ ^ 450⌉₊ : ℕ) : ℝ) ≤ Real.sqrt ((Θ ^ 226) ^ 2) := Real.sqrt_le_sqrt (hc.trans h_theta_pow_le_sq)
    _ = Θ ^ 226 := Real.sqrt_sq (by positivity)

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.power_and_exponential_bounds
