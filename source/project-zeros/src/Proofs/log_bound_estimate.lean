module

public import Proofs.sieve_certificate

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates

open additive_combinatorics_sieve

theorem log_bound {ce c : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h : ℝ} (hs : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h) (hx : 0 < x) :
    c * Real.log (h * sc.T) ≤ B * Real.log x := by
  have hT : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.sc_T_lower_bound
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hT c) hs.t_pow_le_h
  have hpos : 0 < (h * sc.T) ^ c := pow_pos (mul_pos hh hT) c
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_extra_bound_2 : sc.lo ≤ sc.Y := le_trans (sc.scaled_component_has P hP).1 (sc.scaled_component_has P hP).2
  rw [← Real.log_pow]
  exact le_trans (Real.log_le_log hpos (le_trans hs.lower_endpoint_bound h_extra_bound_2)) hs.log_y_bound_4

end spectral_character_approximation.sieve_construction_estimates
