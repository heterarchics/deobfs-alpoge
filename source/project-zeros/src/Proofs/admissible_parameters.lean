module

public import Proofs.zmod_sieve_equidistribution

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve

structure filter_condition_structure (c : ℕ) (Θ : ℝ) (sc : sieve_parameter_context) (h η : ℝ) (M : ℕ) : Prop where
  main_hypothesis_implies_conclusion_main_hypothesis_bundle : zmod_equidistribution_main.sieve_condition sc
  linear_log_cubic_bound : sc.e ≤ (sc.T ^ c)⁻¹
  h_inv_le_tau : h⁻¹ ≤ sc.τ
  lower_endpoint_bound : (h * sc.T) ^ c ≤ sc.lo
  scale_bound : (h * sc.T) ^ c ≤ sc.ω.Λ
  lo_is_nat_floor : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.frame_prop_condition ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  Y_sandwich_bound : sc.Y ≤ 2 * sc.lo
  threshold_bound_5 : (h * sc.T) ^ c ≤ sc.G
  theta_power_bound_5 : Θ ^ c ≤ sc.T
  t_upper_bound : sc.T ^ c ≤ h
  size_le_t_pow : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  h_eta_pos_4 : 0 < η
  eta_bound_7 : η ≤ Θ ^ (-(c : ℝ))
  base_log_T_leq_log_hT : Real.log sc.T ≤ Θ
  log_y_bound_3 : Real.log sc.Y ≤ Θ
  h_log_bound_137 : sc.n * Real.log sc.Y ≤ Θ
  eta_lower_bound_2 : sc.T ^ (-(1 / 2 : ℝ)) ≤ η
  g_power_le_omega : sc.G ^ c ≤ sc.ω.Λ

end spectral_character_approximation.canonical_submodule_pair
