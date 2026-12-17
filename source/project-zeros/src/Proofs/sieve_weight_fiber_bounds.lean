module
public import Proofs.sieve_weighted_measure

@[expose] public section

noncomputable section

namespace spectral_character_approximation.normalization_structure.galois_compositum_lift.sieve_weight_fiber_structure

open additive_combinatorics_sieve

theorem sieve_context_lower_bounds (sc : sieve_parameter_context) : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
  exact h7.trans (sc.scaled_component_has P hP).2

theorem downward_closing {c c' : ℕ} {sc : sieve_parameter_context} {g : Parameters} (hcc : c ≤ c') (h : integral_section_main c' sc g sc.T) :
    integral_section_main c sc g sc.T := by
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have h_continuous_3 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hcc
  have house_pow_le_pow_house : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := by
    rcases Nat.eq_zero_or_pos c' with h0 | h0
    · have hc0 : c = 0 := by omega
      rw [hc0, h0]
    · have h_bound_122 : sc.T ≤ g.β := le_trans (le_self_pow₀ hT (by omega)) h3
      have h_coeff_eq_5 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
      exact pow_le_pow_right₀ h_coeff_eq_5 hcc
  refine ⟨h1, h2, h_continuous_3.trans h3, house_pow_le_pow_house.trans h4, house_pow_le_pow_house.trans h5, reduction_coordinate_height_dichotomy, ?_, z_sub_x_ne_zero⟩
  intro P hP
  obtain ⟨hP1, hP2⟩ := h7 P hP
  refine ⟨hP1, hP2.trans ?_⟩
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos valuation_subring_integral c) h_continuous_3
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem antitone_in_c_sieve_weight_fiber_structure_3 {c c' : ℕ} {sc : sieve_parameter_context} {g : Parameters} (hcc : c ≤ c') (h : main_hypothesis_bundle_main_sieve_estimate c' sc g) : main_hypothesis_bundle_main_sieve_estimate c sc g := by
  obtain ⟨⟨he, hβ⟩, hw⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  exact ⟨⟨he.trans (inv_anti₀ (pow_pos valuation_subring_integral c) (pow_le_pow_right₀ hT hcc)), hβ⟩, downward_closing hcc hw⟩

end spectral_character_approximation.normalization_structure.galois_compositum_lift.sieve_weight_fiber_structure
