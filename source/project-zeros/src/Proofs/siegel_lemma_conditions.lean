module

public import Proofs.sieve_weighted_measure
public import Proofs.field_approximation_sieve

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve

structure mirror_pair_structure (c : ℕ) (B x : ℝ) (sc : sieve_parameter_context) (h : ℝ) : Prop where
  sc_T_lower_bound : x ^ c ≤ sc.T
  n_eq : sc.n = ⌈x⌉₊
  linear_log_cubic_bound : sc.e ≤ (sc.T ^ c)⁻¹
  h_inv_le_tau : h⁻¹ ≤ sc.τ
  t_bound : 100 * sc.T * h⁻¹ ≤ sc.τ
  t_pow_le_h : sc.T ^ c ≤ h
  lower_endpoint_bound : (h * sc.T) ^ c ≤ sc.lo
  scale_bound : (h * sc.T) ^ c ≤ sc.ω.Λ
  lo_is_nat_floor : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.frame_prop_condition ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  Y_sandwich_bound : sc.Y ≤ 2 * sc.lo
  log_y_bound_4 : Real.log sc.Y ≤ B * Real.log x
  threshold_bound_5 : (h * sc.T) ^ c ≤ sc.G
  sieve_bound_2 : sc.G ^ c ≤ sc.ω.Λ

structure galois_siegel_lemma_conditions {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L)
    (c : ℕ) (B x : ℝ) (sc : sieve_parameter_context) (h : ℝ) : Prop extends mirror_pair_structure c B x sc h where
  field_sieve_condition : w.field_approximation_condition_field_sieve_construction sc.ω ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  bound_le_S : w.supported_by_K_only ^ 10 ≤ Real.log x


structure relaxed_siegel_lemma_conditions (c : ℕ) (B x : ℝ) (sc : sieve_parameter_context) (h : ℝ) : Prop where
  sc_T_lower_bound : x ^ c ≤ sc.T
  n_le_two_en : sc.n ≤ ⌈x⌉₊
  linear_log_cubic_bound : sc.e ≤ (sc.T ^ c)⁻¹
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

theorem mirror_pair_structure.toD {c : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h : ℝ} (hs : mirror_pair_structure c B x sc h) : relaxed_siegel_lemma_conditions c B x sc h :=
  ⟨hs.sc_T_lower_bound, hs.n_eq.le, hs.linear_log_cubic_bound, hs.h_inv_le_tau, hs.t_pow_le_h, hs.lower_endpoint_bound, hs.scale_bound, hs.lo_is_nat_floor, hs.thin, hs.Y_sandwich_bound,
    hs.log_y_bound_4, hs.threshold_bound_5, hs.sieve_bound_2⟩

theorem _root_.additive_combinatorics_sieve.sieve_parameter_context.log_Y_linear_bound (sc : sieve_parameter_context) (m : ℕ) (hm : m ≤ sc.n) : m * Real.log sc.Y ≤ sc.T := by
  rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
  · calc (m : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY
      _ ≤ sc.T := sc.log_bound_34
  · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hY.le
    linarith [sc.sc_T_lower_bound]

def _root_.additive_combinatorics_sieve.sieve_parameter_context.sieve_truncate_n (sc : sieve_parameter_context) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) : sieve_parameter_context :=
  { sc with n := m, n_at_least_one := h1, log_bound_34 := sc.log_Y_linear_bound m hm }

theorem _root_.additive_combinatorics_sieve.sieve_parameter_context.error_bound_at_reduced_T (sc : sieve_parameter_context) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.e ≤ 1 / T₁ :=
  sc.linear_log_cubic_bound.trans (one_div_le_one_div_of_le (by linarith) h3)

theorem _root_.additive_combinatorics_sieve.sieve_parameter_context.tau_bound_at_reduced_T (sc : sieve_parameter_context) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.τ ≤ (sc.e / T₁) ^ 4 := by
  have he := sc.chain_edge_lengths_positive
  have analytic_approx : 0 < T₁ := by linarith
  have h : sc.e / sc.T ≤ sc.e / T₁ := div_le_div_of_nonneg_left he.le analytic_approx h3
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith [sc.sc_T_lower_bound])
  exact sc.tau_le_bound_2.trans (pow_le_pow_left₀ h0 h 4)

def _root_.additive_combinatorics_sieve.sieve_parameter_context.flat_set_T (sc : sieve_parameter_context) (T₁ : ℝ) (h1 : sc.n * Real.log sc.Y ≤ T₁) (h2 : 100 ≤ T₁)
    (h3 : T₁ ≤ sc.T) : sieve_parameter_context where
  ω := sc.ω
  n := sc.n
  T := T₁
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  scaled_component_has := sc.scaled_component_has
  n_at_least_one := sc.n_at_least_one
  log_bound_34 := h1
  sc_T_lower_bound := h2
  t_upper_bound := h3.trans sc.t_upper_bound
  chain_edge_lengths_positive := sc.chain_edge_lengths_positive
  linear_log_cubic_bound := additive_combinatorics_sieve.sieve_parameter_context.error_bound_at_reduced_T sc T₁ h2 h3
  tau_positive_2 := sc.tau_positive_2
  tau_le_bound_2 := additive_combinatorics_sieve.sieve_parameter_context.tau_bound_at_reduced_T sc T₁ h2 h3
  scale_bound := sc.scale_bound

end spectral_character_approximation
