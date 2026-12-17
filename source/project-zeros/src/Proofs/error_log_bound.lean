module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace spectral_character_approximation.sieve_error_bounds.main_error_log_bound

theorem support_element_bounds (c₂ : ℕ) {S z k N T β t : ℝ} (hS : 100 ≤ S) (norm_nonneg_z : 0 ≤ z) (h_witness_3 : z ≤ S) (from_membership : 1 ≤ k)
    (h_local_property : k ≤ S) (hN : S ^ 20 ≤ N) (h_meet_step : N ^ 10 ≤ T) (hT : S ^ 30 ≤ T) (hβ : T ^ 30 ≤ β) (height_of_finite_family_nonneg : 0 ≤ t)
    (ht : t ≤ 2 * z * β) :
    N * (k * (β / (2 * T))) + N * ((S ^ 7)⁻¹ * (10 * t * √(k * z))) +
        (√N * (√(k * (z + 1)) + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * √(k * z)) +
        (√N * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * √(k * N * z)) ≤ k * N * β / S ^ 4 ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
          Real.log (2 * (N * (S ^ c₂ + 2)) / (N ^ 2 * S ^ 10)⁻¹) ≤
        2 * (k * N) * β * S ^ (2 * c₂ + 13) := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have nonempty_set : S ≠ 0 := hS0.ne'
  have s_pow_20_pos : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
  have valuation_bound_submodule_2 : 0 < N := by linarith
  have n_ne_zero : N ≠ 0 := valuation_bound_submodule_2.ne'
  have n_ge_hundred : 100 ≤ N := by linarith
  have analytic_approx : 1 ≤ T := by linarith [one_le_pow₀ (n := 30) hS1]
  have valuation_subring_integral : 0 < T := by linarith
  have h_indep_family_2 : T ≤ T ^ 30 := le_self_pow₀ analytic_approx (by norm_num)
  have beta_ne_zero : 0 < β := by linarith
  have h_mem_norm : N ^ 10 ≤ β := by linarith
  have sixteen_le_s : 16 ≤ S ^ 10 := by linarith [le_self_pow₀ (n := 10) hS1 (by norm_num)]
  refine ⟨?_, ?_⟩
  · have h_sqrt_factor : √(k * N * z) = √N * √(k * z) := by
      rw [show k * N * z = N * (k * z) by ring, Real.sqrt_mul valuation_bound_submodule_2.le]
    rw [h_sqrt_factor]
    have s_pow_10_le_sqrt_n : S ^ 10 ≤ √N := by
      have h := Real.sqrt_le_sqrt (show (S ^ 10) ^ 2 ≤ N by rw [← pow_mul]; exact hN)
      rwa [Real.sqrt_sq (by positivity)] at h
    have sqrt_sq_eq_3 : √N ^ 2 = N := Real.sq_sqrt valuation_bound_submodule_2.le
    have h_sqrt_bound_17 : √(k * z) ≤ S := by
      have h := Real.sqrt_le_sqrt (show k * z ≤ S * S from mul_le_mul h_local_property h_witness_3 norm_nonneg_z hS0.le)
      rwa [Real.sqrt_mul_self hS0.le] at h
    have h_sqrt_bound_4 : √(k * (z + 1)) ≤ 2 * S := by
      have h := Real.sqrt_le_sqrt (show k * (z + 1) ≤ (2 * S) ^ 2 by
        have h1 := mul_le_mul h_local_property (show z + 1 ≤ S + 1 by linarith) (by linarith) hS0.le
        have h2 := mul_le_mul_of_nonneg_left hS1 hS0.le
        linarith)
      rwa [Real.sqrt_sq (by positivity)] at h
    set scaled_partial_sum_probabilistic_independence_bounds_3 := √N with hsN
    set sk := √(k * z) with hsk
    set sqrt_val := √(k * (z + 1)) with h_sqrt_def
    have h_sqrt_nonneg_13 : 0 ≤ sk := Real.sqrt_nonneg _
    have sqrt_nonneg_4 : 0 ≤ sqrt_val := Real.sqrt_nonneg _
    have h_size_bound_4 : 1 ≤ scaled_partial_sum_probabilistic_independence_bounds_3 := le_trans (one_le_pow₀ hS1) s_pow_10_le_sqrt_n
    have htS : t ≤ 2 * S * β := by
      have := mul_le_mul_of_nonneg_right h_witness_3 beta_ne_zero.le
      linarith
    have t_sk_bound : t * sk ≤ 2 * S ^ 2 * β := by
      have := mul_le_mul htS h_sqrt_bound_17 h_sqrt_nonneg_13 (by positivity)
      linarith
    have h_delta_bound_3 : 0 ≤ 10 * t * sk := by positivity
    have hρ : 10 * t * sk ≤ 20 * S ^ 2 * β := by linarith
    set X := k * N * β / (5 * S ^ 4) with hX
    have h_log_height_nonneg_4 : 0 ≤ X := by positivity
    have seven_div_s_le : (S ^ 7)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
    have h_inv_nonneg : 0 ≤ (S ^ 7)⁻¹ := by positivity
    have v_le_bound_expr : ∀ c : ℝ, c ≤ 20 → c * N * β / S ^ 5 ≤ X := by
      intro c hc
      rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
      have lam_ge_hundred : 100 ≤ k * S := by
        have := mul_le_mul_of_nonneg_right from_membership hS0.le
        linarith
      have h_norm_not_dvd : 0 ≤ N * β * S ^ 4 := by positivity
      have ha := mul_le_mul_of_nonneg_left lam_ge_hundred h_norm_not_dvd
      have hb := mul_le_mul_of_nonneg_left hc h_norm_not_dvd
      have e : N * β * S ^ 4 * (k * S) = k * N * β * S ^ 5 := by ring
      linarith
    have h1 : N * (k * (β / (2 * T))) ≤ X := by
      rw [show N * (k * (β / (2 * T))) = k * N * β / (2 * T) by ring]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h_pos_anti : 100 ≤ S ^ 26 := by linarith [le_self_pow₀ (n := 26) hS1 (by norm_num)]
      have t_pow_bound_2 : S ^ 30 = S ^ 4 * S ^ 26 := by ring
      have := mul_le_mul_of_nonneg_left h_pos_anti (by positivity : (0 : ℝ) ≤ S ^ 4)
      linarith
    have h2 : N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ X := by
      calc N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ N * ((S ^ 7)⁻¹ * (20 * S ^ 2 * β)) := by gcongr
        _ = 20 * N * β / S ^ 5 := by field_simp; try ring
        _ ≤ X := v_le_bound_expr 20 (by norm_num)
    have h3 : (scaled_partial_sum_probabilistic_independence_bounds_3 * (sqrt_val + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk) ≤ X := by
      have pow_k_eq_16 : 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ = 16 / S ^ 10 by field_simp,
          div_le_one (by positivity)]
        exact sixteen_le_s
      have hc : scaled_partial_sum_probabilistic_independence_bounds_3 * (sqrt_val + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 4 * S * scaled_partial_sum_probabilistic_independence_bounds_3 := by
        have ha : scaled_partial_sum_probabilistic_independence_bounds_3 * (sqrt_val + (S ^ 7)⁻¹) ≤ scaled_partial_sum_probabilistic_independence_bounds_3 * (2 * S + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have w_scaled_bound : scaled_partial_sum_probabilistic_independence_bounds_3 ≤ S * scaled_partial_sum_probabilistic_independence_bounds_3 := le_mul_of_one_le_left (by linarith) hS1
        linarith
      have h_deep_component : 400 * S ^ 7 ≤ k * scaled_partial_sum_probabilistic_independence_bounds_3 := by
        have det_diophantine : 400 ≤ S ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num) hS 3
          norm_num at this
          linarith
        have e : S ^ 10 = S ^ 3 * S ^ 7 := by ring
        have h1 := mul_le_mul_of_nonneg_right det_diophantine (by positivity : (0 : ℝ) ≤ S ^ 7)
        have h2 := mul_le_mul_of_nonneg_right from_membership (by linarith : (0 : ℝ) ≤ scaled_partial_sum_probabilistic_independence_bounds_3)
        linarith
      calc (scaled_partial_sum_probabilistic_independence_bounds_3 * (sqrt_val + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk)
          ≤ (4 * S * scaled_partial_sum_probabilistic_independence_bounds_3) * (20 * S ^ 2 * β) := mul_le_mul hc hρ h_delta_bound_3 (by positivity)
        _ ≤ X := by
          rw [hX, le_div_iff₀ (by positivity), ← sqrt_sq_eq_3]
          have hb : 0 ≤ scaled_partial_sum_probabilistic_independence_bounds_3 * β := by positivity
          have := mul_le_mul_of_nonneg_right h_deep_component hb
          linarith
    have h4 : (scaled_partial_sum_probabilistic_independence_bounds_3 * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (scaled_partial_sum_probabilistic_independence_bounds_3 * sk)) ≤ X := by
      have hA : 1 ≤ scaled_partial_sum_probabilistic_independence_bounds_3 * (S ^ 7)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have : S ^ 7 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
        linarith
      have hB : 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 4 * N * (N ^ 2 * S ^ 10)⁻¹ = 4 / (N * S ^ 10) by field_simp; try ring,
          div_le_one (by positivity)]
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ N by linarith)
          (by positivity : (0 : ℝ) ≤ S ^ 10)
        linarith
      have hc : scaled_partial_sum_probabilistic_independence_bounds_3 * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 2 * (scaled_partial_sum_probabilistic_independence_bounds_3 * (S ^ 7)⁻¹) := by linarith
      have hd : t * (scaled_partial_sum_probabilistic_independence_bounds_3 * sk) ≤ scaled_partial_sum_probabilistic_independence_bounds_3 * (2 * S ^ 2 * β) := by
        rw [show t * (scaled_partial_sum_probabilistic_independence_bounds_3 * sk) = scaled_partial_sum_probabilistic_independence_bounds_3 * (t * sk) by ring]
        exact mul_le_mul_of_nonneg_left t_sk_bound (by linarith)
      calc (scaled_partial_sum_probabilistic_independence_bounds_3 * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (scaled_partial_sum_probabilistic_independence_bounds_3 * sk))
          ≤ (2 * (scaled_partial_sum_probabilistic_independence_bounds_3 * (S ^ 7)⁻¹)) * (scaled_partial_sum_probabilistic_independence_bounds_3 * (2 * S ^ 2 * β)) :=
            mul_le_mul hc hd (by positivity) (by positivity)
        _ = 4 * N * β / S ^ 5 := by rw [← sqrt_sq_eq_3]; field_simp; try ring
        _ ≤ X := v_le_bound_expr 4 (by norm_num)
    have bounded_height_and_index_main_implication : k * N * β / S ^ 4 = 5 * X := by rw [hX]; field_simp; try ring
    rw [bounded_height_and_index_main_implication]
    linarith
  · set y := S ^ c₂ with hy
    have hy1 : 1 ≤ y := one_le_pow₀ hS1
    have house_pow_le_pow_house : S ^ (2 * c₂ + 13) = y ^ 2 * S ^ 13 := by rw [hy]; ring
    have hx : 2 * (N * (y + 2)) / (N ^ 2 * S ^ 10)⁻¹ = 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      rw [div_inv_eq_mul]; ring
    rw [hx, house_pow_le_pow_house]
    have nonvanishing_log_representation : Real.log (2 * N ^ 3 * (y + 2) * S ^ 10) ≤ 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * N ^ 3 * (y + 2) * S ^ 10)
      linarith
    have h_scaled_bound_8 : 36000 ≤ N ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) n_ge_hundred 3
      norm_num at this
      linarith
    have field_extension_transfer : N ^ 7 ≤ N ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_delta_lt : 36000 * N ^ 4 ≤ β := by
      have : 36000 * N ^ 4 ≤ N ^ 3 * N ^ 4 :=
        mul_le_mul_of_nonneg_right h_scaled_bound_8 (by positivity)
      have e : N ^ 3 * N ^ 4 = N ^ 7 := by ring
      linarith
    have hyy' : y ≤ y ^ 2 := by
      have := mul_le_mul_of_nonneg_left hy1 (by linarith : (0 : ℝ) ≤ y)
      nlinarith
    have h_eval_pair : (y + 2) ^ 2 ≤ 9 * y ^ 2 := by nlinarith
    have h_s_le_w : 1 ≤ S ^ 13 := one_le_pow₀ hS1
    have h_one_le_k : y ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 ≤ y ^ 2 * S ^ 13 := le_mul_of_one_le_right (by positivity) h_s_le_w
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) from_membership
      linarith [hyy']
    have transfer_prop_a : y ^ 2 * S ^ 10 ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 * S ^ 10 ≤ y ^ 2 * S ^ 13 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) (by positivity)
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) from_membership
      linarith
    have h_norm_not_dvd : 0 ≤ N * β := by positivity
    calc N * (β * y) + N * 2000 * (N * (y + 2)) * Real.log (2 * N ^ 3 * (y + 2) * S ^ 10)
        ≤ N * (β * y) + N * 2000 * (N * (y + 2)) * (2 * N ^ 3 * (y + 2) * S ^ 10) := by
          gcongr
      _ = N * β * y + 4000 * N ^ 5 * (y + 2) ^ 2 * S ^ 10 := by ring
      _ ≤ N * β * y + 36000 * N ^ 4 * (N * y ^ 2 * S ^ 10) := by
          have := mul_le_mul_of_nonneg_left h_eval_pair (by positivity : (0 : ℝ) ≤ 4000 * N ^ 5 * S ^ 10)
          linarith
      _ ≤ N * β * y + β * (N * y ^ 2 * S ^ 10) := by gcongr
      _ ≤ 2 * (k * N) * β * (y ^ 2 * S ^ 13) := by
          have h1 := mul_le_mul_of_nonneg_left h_one_le_k h_norm_not_dvd
          have h2 := mul_le_mul_of_nonneg_left transfer_prop_a h_norm_not_dvd
          linarith

end spectral_character_approximation.sieve_error_bounds.main_error_log_bound
