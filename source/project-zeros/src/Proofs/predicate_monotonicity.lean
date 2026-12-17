module

public import Proofs.sieve_certificate

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.grid_index_bounds

open additive_combinatorics_sieve

theorem predicate_monotone_in_c_grid_index_bounds {ce c c' : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : sieve_bootstrap_existence.sieve_certificate_structure ce c' B x sc h) : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.t_upper_bound
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.t_pow_le_h
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.sc_T_lower_bound, hs.n_le_two_en, hs.h_inv_le_tau, (pow_le_pow_right₀ hT hc).trans hs.t_pow_le_h,
    (pow_le_pow_right₀ h_mem_t hc).trans hs.lower_endpoint_bound, (pow_le_pow_right₀ h_mem_t hc).trans hs.scale_bound, hs.lo_is_nat_floor, ?_, hs.Y_sandwich_bound,
    hs.log_y_bound_4, (pow_le_pow_right₀ h_mem_t hc).trans hs.threshold_bound_5, (pow_le_pow_right₀ hG hc).trans hs.sieve_bound_2, hs.minimal_poly_degree_equals_height, hs.h_bound_le_tau⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end spectral_character_approximation.main_sieve_estimate.grid_index_bounds
