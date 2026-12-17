module

public import Proofs.gauss_sum_modulus_scaling
public import Proofs.sieve_certificate
public import Proofs.zmod_sieve_equidistribution

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem exp_bound_by_power_sieve_construction_estimates {c : ℕ} {Θ y : ℝ} (hΘ : 100 ≤ Θ) (hy : y ≤ c * Real.log Θ + 2) :
    Real.exp y ≤ Θ ^ (c + 1) := by
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have e2_intertwining : Real.exp 2 ≤ Θ := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith
  calc Real.exp y ≤ Real.exp (c * Real.log Θ + 2) := Real.exp_le_exp.mpr hy
    _ = Θ ^ c * Real.exp 2 := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log h_cast_nonneg_4]
    _ ≤ Θ ^ c * Θ := by gcongr
    _ = Θ ^ (c + 1) := (pow_succ Θ c).symm

theorem nat_le_power_of_ge_two {Θ : ℝ} (hΘ : 2 ≤ Θ) (n : ℕ) : (n : ℝ) ≤ Θ ^ n := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) n
  rw [add_sub_cancel] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem sieve_construction_main : ∀ c₀ c : ℕ, ∃ c' : ℕ, ∀ (ce : ℕ) (B x : ℝ) (sc : sieve_parameter_context) (h η Θ : ℝ) (hh : 0 < h) (hη : 0 < η)
    (eta_bound : η ≤ 1 / 50) (i₀ uniform_zero_bound : ℕ), sieve_bootstrap_existence.sieve_certificate_structure ce c' B x sc h → c₀ ≤ ce → zmod_equidistribution_main.sieve_condition sc → 100 ≤ Θ →
    Θ ^ c' ≤ sc.T → η⁻¹ ≤ Θ → (i₀ : ℝ) * η ≤ c * Real.log Θ + 1 → uniform_zero_bound = ⌈Real.log 2 / η⌉₊ →
    main_hypothesis_bundle_main_sieve_estimate c₀ sc (Base.make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound) ∧ integral_section_main c sc (Base.make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound) sc.T ∧
      ((Base.make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).β * sc.T) ^ c ≤ sc.G := by
  intro c₀ c
  refine ⟨c₀ + c + 6, ?_⟩
  intro ce B x sc h η Θ hh hη eta_bound i₀ uniform_zero_bound hS hce _ hΘ h_scaled_bound_le_threshold h_inv_eta_le_theta hi₀ h_coeff_integrality
  obtain ⟨g, hg⟩ : ∃ g, g = Base.make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound := ⟨_, rfl⟩
  rw [← hg]
  have hβ : g.β = h * Real.exp (-((i₀ : ℝ) * η)) := by rw [hg]; rfl
  have h_le_add : g.K = i₀ + uniform_zero_bound := by rw [hg]; rfl
  have h_remainder_9 : g.η = η := by rw [hg]; rfl
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have pow_le_sc : ∀ n, n ≤ c₀ + c + 6 → Θ ^ n ≤ sc.T := fun n hn =>
    (pow_le_pow_right₀ h_defect_lower_bound hn).trans h_scaled_bound_le_threshold
  have nonvanishing_log_representation : 0 ≤ Real.log Θ := Real.log_nonneg h_defect_lower_bound
  have h_log_finrank_le : Real.log Θ ≤ Θ := (Real.log_le_sub_one_of_pos h_cast_nonneg_4).trans (by linarith)
  have h_eta : 0 < η⁻¹ := inv_pos.mpr hη
  have linear_le_tower : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have h_log_two_nonneg_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hE : Real.exp (i₀ * η) ≤ sc.T :=
    (exp_bound_by_power_sieve_construction_estimates hΘ (by linarith)).trans (pow_le_sc (c + 1) (by omega))
  have bound_lt_log_two : (uniform_zero_bound : ℝ) < Real.log 2 / η + 1 := by
    rw [h_coeff_integrality]; exact Nat.ceil_lt_add_one (div_nonneg h_log_two_nonneg_3 hη.le)
  have h_mul_eta_le_log : (uniform_zero_bound : ℝ) * η ≤ 1 := by
    have h1 : (uniform_zero_bound : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right bound_lt_log_two hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h1
    linarith
  have h_theta_plus_one : (uniform_zero_bound : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * η⁻¹ := mul_le_mul_of_nonneg_right (by linarith) h_eta.le
        _ ≤ Θ := by linarith
    linarith
  have hi : (i₀ : ℝ) ≤ (c * Θ + 1) * Θ := by
    have h1 : (i₀ : ℝ) = (i₀ * η) * η⁻¹ := by field_simp
    have h2 : (c : ℝ) * Real.log Θ + 1 ≤ c * Θ + 1 := by
      have := Nat.cast_nonneg (α := ℝ) c
      nlinarith
    rw [h1]
    exact mul_le_mul (hi₀.trans h2) h_inv_eta_le_theta h_eta.le (by positivity)
  have hK : (g.K : ℝ) ≤ sc.T := by
    rw [h_le_add]
    push_cast
    have hc := nat_le_power_of_ge_two (by linarith : (2 : ℝ) ≤ Θ) (c + 3)
    push_cast at hc
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have h3 : (i₀ : ℝ) + uniform_zero_bound ≤ (c + 3) * Θ ^ 2 := by nlinarith
    calc (i₀ : ℝ) + uniform_zero_bound ≤ (c + 3) * Θ ^ 2 := h3
      _ ≤ Θ ^ (c + 3) * Θ ^ 2 := by gcongr
      _ = Θ ^ (c + 5) := by rw [← pow_add]
      _ ≤ sc.T := pow_le_sc (c + 5) (by omega)
  have k_eta_bound_2 : Real.exp (g.K * g.η) ≤ sc.T := by
    rw [h_le_add, h_remainder_9]
    push_cast
    refine (exp_bound_by_power_sieve_construction_estimates hΘ ?_).trans (pow_le_sc (c + 1) (by omega))
    nlinarith
  have h_mem_t : 1 ≤ h * sc.T := by
    have : 1 ≤ h := (one_le_pow₀ analytic_approx).trans hS.t_pow_le_h
    nlinarith
  have quot_bound : g.β ≤ h := by
    rw [hβ]
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := Nat.cast_nonneg (α := ℝ) i₀; nlinarith
    nlinarith
  have beta_in_t : ∀ d, d ≤ c₀ + c + 6 → (g.β * sc.T) ^ d ≤ (h * sc.T) ^ (c₀ + c + 6) := by
    intro d hd
    calc (g.β * sc.T) ^ d ≤ (h * sc.T) ^ d :=
          pow_le_pow_left₀ (mul_nonneg g.beta_pos_x.le valuation_subring_integral.le) (by nlinarith) d
      _ ≤ (h * sc.T) ^ (c₀ + c + 6) := pow_le_pow_right₀ h_mem_t hd
  have snd_2 : ∀ d, d + 1 ≤ c₀ + c + 6 → integral_section_main d sc g sc.T := by
    intro d hd
    unfold integral_section_main
    refine ⟨hK, k_eta_bound_2, ?_, (beta_in_t d (by omega)).trans hS.lower_endpoint_bound, (beta_in_t d (by omega)).trans hS.scale_bound,
      hS.lo_is_nat_floor, ?_, hS.Y_sandwich_bound⟩
    · rw [hβ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      calc sc.T ^ d * Real.exp (i₀ * η) ≤ sc.T ^ d * sc.T := by gcongr
        _ = sc.T ^ (d + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ (c₀ + c + 6) := pow_le_pow_right₀ analytic_approx hd
        _ ≤ h := hS.t_pow_le_h
    · have hinv : (sc.T ^ (c₀ + c + 6))⁻¹ ≤ (sc.T ^ d)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega))
      intro P hP
      obtain ⟨h1, h2⟩ := hS.thin P hP
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  refine ⟨?_, snd_2 c (by omega), (beta_in_t c (by omega)).trans hS.threshold_bound_5⟩
  unfold main_hypothesis_bundle_main_sieve_estimate
  refine ⟨⟨?_, ?_⟩, snd_2 c₀ (by omega)⟩
  · rw [hS.minimal_poly_degree_equals_height]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hce)
  · rw [hβ, mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (i₀ * η) ≤ h⁻¹ * sc.T := mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.h_bound_le_tau

end spectral_character_approximation.sieve_construction_estimates
