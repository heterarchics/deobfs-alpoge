module

public import Proofs.lattice_encoding_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.weighted_indicator_approximation.parametric_inequality_bounds

open additive_combinatorics_sieve

theorem main_parametric_bounds {ce C c : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h η ε Θ : ℝ} {m κ kl uniform_zero_bound N R : ℕ}
    (hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R) (hc : 3000 ≤ c) (e : ℕ)
    (he : 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2) :
    1 ≤ κ ∧ (m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * 2 ^ e ∧ sc.T ≤ (base_height_threshold h : ℝ) ∧ (base_height_threshold h : ℝ) ≤ sc.G ∧
      (κ : ℝ) * ⌈(base_height_threshold h : ℝ) * sc.G ^ 2⌉₊ ≤ sc.G ^ 4 ∧
      ∀ (galois_orbit_finiteness_2 cf : ℕ) (β : ℝ), galois_orbit_finiteness_2 ≤ C → cf ≤ c → 0 < β → β ≤ h →
        (galois_orbit_finiteness_2 : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ 2 ^ e := by
  have hs := hS.transcendental_adjoin_dedekind_finite
  have hc1 : 1 ≤ c := le_trans (by norm_num) hc
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_sc_lower_bound
  have analytic_approx : 1 ≤ sc.T := le_trans (by norm_num) h_sc_lower_bound
  have hh : 0 < h := hS.hh
  have iterated_tower_bounds_2 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ analytic_approx (by omega : 2 ≤ c)).trans hs.t_pow_le_h
  have height_product_bound : sc.T ≤ h := by nlinarith
  have h_mem_t : h ≤ h * sc.T := by nlinarith
  have h_scaled_bound_21 : 100 * h ≤ h * sc.T := by nlinarith
  have one_le_ht : 1 ≤ h * sc.T := by nlinarith
  have h_pow_le_pow_33 : h * sc.T ≤ (h * sc.T) ^ c := by simpa using pow_le_pow_right₀ one_le_ht hc1
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_extra_bound_2 : sc.lo ≤ sc.Y := le_trans (sc.scaled_component_has P hP).1 (sc.scaled_component_has P hP).2
  have linear_bound : (h * sc.T) ^ c ≤ sc.Y := hs.lower_endpoint_bound.trans h_extra_bound_2
  have hY : h * sc.T ≤ sc.Y := h_pow_le_pow_33.trans linear_bound
  have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith
  have log_height_nonneg : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.n_at_least_one
  have h_strict_witness : sc.Y ≤ sc.Y ^ sc.n := by simpa using pow_le_pow_right₀ h_r_bound_le_qy hn1
  have h_poly_coeff_nonneg : 0 ≤ sc.Y ^ sc.n := pow_nonneg log_height_nonneg.le _
  have hG : h * sc.T ≤ sc.G := h_pow_le_pow_33.trans hs.threshold_bound_5
  have h_maps_to_set : h ≤ sc.G := h_mem_t.trans hG
  have h_scale_lower : (100 : ℝ) ≤ sc.G := h_sc_lower_bound.trans sc.t_upper_bound
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have h_third_3 : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound hc).trans hS.theta_c_le_t
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := (by simpa using pow_le_pow_right₀ h_defect_lower_bound hc1 : Θ ≤ Θ ^ c).trans hS.theta_c_le_t
  have key : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [h1]
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg h_cast_nonneg_4 3) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) := by
          apply Real.rpow_le_rpow (pow_nonneg (pow_nonneg h_cast_nonneg_4 3) _) _ (by positivity)
          exact (by ring : (Θ ^ 3) ^ (1000 : ℕ) = Θ ^ 3000).trans_le h_third_3
  have theta_cubed_bound : Θ * (Θ + 1) ≤ Θ ^ 3 := by
    have h3 : Θ ^ 3 = Θ * (Θ * Θ) := by ring
    rw [h3]
    apply mul_le_mul_of_nonneg_left _ h_cast_nonneg_4
    nlinarith
  have h_pow_le_pow_three : sc.Y ^ (3 * sc.n) ≤ 2 ^ e := by
    rw [← Real.exp_log (pow_pos log_height_nonneg (3 * sc.n)), ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ e)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith [he]
  have hsplit : sc.Y ^ (3 * sc.n) = sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by ring
  have hϖ : (base_height_threshold h : ℝ) = 2 / 5 * h := by
    unfold base_height_threshold
    exact Real.coe_toNNReal _ (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.kappa_threshold]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2))
  · have hm := hS.m_le_theta
    nlinarith
  · have hm := hS.m_le_theta
    have hk := hS.kappa_le_theta_2
    have transition_matrix_existence : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) h_cast_nonneg_4
    linarith
  · have hτ : 0 < sc.τ := sc.tau_positive_2
    have h_cont_within : sc.T ≤ sc.τ * h := by
      have := mul_le_mul_of_nonneg_right hs.h_bound_le_tau hh.le
      rwa [mul_assoc, inv_mul_cancel₀ hh.ne', mul_one] at this
    have hB : 10 * h ≤ sc.Y ^ (2 * sc.n) := by
      have : sc.Y ≤ sc.Y ^ (2 * sc.n) := by simpa using pow_le_pow_right₀ h_r_bound_le_qy (by omega : 1 ≤ 2 * sc.n)
      linarith
    have p1 : sc.Y ^ sc.n * sc.T ≤ sc.Y ^ sc.n * (sc.τ * h) := mul_le_mul_of_nonneg_left h_cont_within h_poly_coeff_nonneg
    have p2 : sc.τ * sc.Y ^ sc.n * (10 * h) ≤ sc.τ * sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg hτ.le h_poly_coeff_nonneg)
    have two_pow_le_ack_three : sc.τ * sc.Y ^ (3 * sc.n) ≤ sc.τ * 2 ^ e := mul_le_mul_of_nonneg_left h_pow_le_pow_three hτ.le
    rw [hsplit] at two_pow_le_ack_three
    nlinarith [p1, p2, two_pow_le_ack_three]
  · rw [hϖ]
    nlinarith
  · rw [hϖ]
    linarith
  · rw [hϖ]
    have hx0 : 0 ≤ 2 / 5 * h * sc.G ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hceil : (⌈2 / 5 * h * sc.G ^ 2⌉₊ : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 + 1 := (Nat.ceil_lt_add_one hx0).le
    have q_bracket_bound : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_maps_to_set (sq_nonneg sc.G)
      have eval_rename_sum_inr_eq_aeval_map : sc.G ^ 3 = sc.G * sc.G ^ 2 := by ring
      rw [eval_rename_sum_inr_eq_aeval_map]
      exact this
    have pm_identity : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have hx : 2 / 5 * h * sc.G ^ 2 + 1 ≤ sc.G ^ 3 := by nlinarith
    have h_le_bound_4 : (κ : ℝ) ≤ sc.G := hS.kappa_le_theta_2.trans (h_scaled_bound_le_threshold.trans sc.t_upper_bound)
    calc (κ : ℝ) * ⌈2 / 5 * h * sc.G ^ 2⌉₊ ≤ sc.G * sc.G ^ 3 :=
          mul_le_mul h_le_bound_4 (hceil.trans hx) (Nat.cast_nonneg _) (by linarith)
      _ = sc.G ^ 4 := by ring
  · intro galois_orbit_finiteness_2 cf β hCf hcf hβ quot_bound
    have h_cy_ne_zero : (galois_orbit_finiteness_2 : ℝ) ≤ sc.Y := by
      have : (galois_orbit_finiteness_2 : ℝ) ≤ C := by exact_mod_cast hCf
      linarith [hS.c_le_theta]
    have spectrum_map_comp : (galois_orbit_finiteness_2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h_cy_ne_zero m).trans (pow_le_pow_right₀ h_r_bound_le_qy hS.m_leq_D_n)
    have h_product_pos : 0 ≤ β * sc.T := mul_nonneg hβ.le valuation_subring_integral.le
    have beta_in_t : β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right quot_bound valuation_subring_integral.le
    have hb2 : (β * sc.T) ^ cf ≤ (h * sc.T) ^ c := by
      by_cases hb : β * sc.T ≤ 1
      · exact (pow_le_one₀ h_product_pos hb).trans (one_le_pow₀ one_le_ht)
      · have hb1 : 1 ≤ β * sc.T := le_of_lt (not_le.mp hb)
        exact (pow_le_pow_right₀ hb1 hcf).trans (pow_le_pow_left₀ h_product_pos beta_in_t c)
    have h_growth_bound_13 : (β * sc.T) ^ cf ≤ sc.Y ^ sc.n := hb2.trans (linear_bound.trans h_strict_witness)
    calc (galois_orbit_finiteness_2 : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * sc.Y ^ sc.n :=
          mul_le_mul (mul_le_mul_of_nonneg_right spectrum_map_comp h_poly_coeff_nonneg) h_growth_bound_13 (pow_nonneg h_product_pos _) (mul_nonneg h_poly_coeff_nonneg h_poly_coeff_nonneg)
      _ = sc.Y ^ (3 * sc.n) := by ring
      _ ≤ 2 ^ e := h_pow_le_pow_three

end spectral_character_approximation.Base.weighted_indicator_approximation.parametric_inequality_bounds
