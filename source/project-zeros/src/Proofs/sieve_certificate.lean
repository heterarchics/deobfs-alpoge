module
public import Proofs.siegel_lemma_conditions

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence
open additive_combinatorics_sieve

structure sieve_certificate_structure (ce c : ℕ) (B x : ℝ) (sc : sieve_parameter_context) (h : ℝ) : Prop where
  sc_T_lower_bound : x ^ c ≤ sc.T
  n_le_two_en : sc.n ≤ ⌈x⌉₊
  h_inv_le_tau : h⁻¹ ≤ sc.τ
  t_pow_le_h : sc.T ^ c ≤ h
  lower_endpoint_bound : (h * sc.T) ^ c ≤ sc.lo
  scale_bound : (h * sc.T) ^ c ≤ sc.ω.Λ
  lo_is_nat_floor : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.frame_prop_condition ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  Y_sandwich_bound : sc.Y ≤ 2 * sc.lo
  log_y_bound_4 : Real.log sc.Y ≤ B * Real.log x
  threshold_bound_5 : (h * sc.T) ^ c ≤ sc.G
  sieve_bound_2 : sc.G ^ c ≤ sc.ω.Λ
  minimal_poly_degree_equals_height : sc.e = (sc.T ^ ce)⁻¹
  h_bound_le_tau : sc.T * h⁻¹ ≤ sc.τ

end spectral_character_approximation.sieve_bootstrap_existence
