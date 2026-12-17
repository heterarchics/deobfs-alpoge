module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

structure hypotheses (ce c : ℕ) (Θ B x : ℝ) (sc : sieve_parameter_context) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] (N' eq eq₂ q₃ : ℕ)
    (k₀ : ℤ) (a b : σ → grid_function_type) (D R o e U δ δ₁ cost_structure h_cost em : ℝ) : Prop where
  transcendental_adjoin_dedekind_finite : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h
  n_eq : sc.n = n
  step : threshold_conditions c Θ sc h η (Fintype.card σ)
  n_at_least_eight : Θ ^ 25 ≤ N'
  lattice_norm_exp_bound : (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)
  log_sum_le_T_sq_div_billion : N' * D ≤ h * sc.T / 2
  m_leq_D_n : (m : ℝ) ≤ n
  h_eta_pos_4 : 0 < η
  eta_bound_7 : η ≤ 1 / 10000
  a_components_have_property : ∀ α, (a α).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η)
  h_valid_encoding_5 : ∀ α, (b α).valid_encoding_structure_conditional_midpoint_protocol r k₀ ⌈Real.log 2 / η⌉
  k_nonpositive : k₀ ≤ 0
  log_bound_9 : c * Real.log (h * sc.T) ≤ n
  y_bound : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq₂
  eta_upper_bound_3 : η ≤ (eq * Real.log 2) ^ (-3 : ℝ)
  exp_neg_keta_le_three_pow : Real.exp (-(k₀ * η)) ≤ Θ
  zeta_bound_2 : ((2 : ℝ) ^ eq₂) * sc.T ^ 10 ≤ 2 ^ eq
  q3_pow_bound : (q₃ : ℝ) * sc.T ^ 10 ≤ 2 ^ eq₂
  q3_bound : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q₃
  log_q_le_t : eq * Real.log 2 ≤ Θ
  h_one_le_r : 1 ≤ R
  theta_K_power_le_T : R ≤ Θ
  nonempty : Nonempty σ
  r_le : (r : ℝ) ≤ sc.n
  cost_structure_2 : cost_structure = sc.T ^ (1 / 1000 : ℝ)
  nonneg_D_when_N_zero : 0 ≤ D
  d_le_h_t : D ≤ h * sc.T
  error_nonnegativity : 0 ≤ e
  linear_log_cubic_bound : e ≤ 1 / 2
  offset_nonneg : 0 ≤ o
  bound_20beta_times_pow : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  delta_nonneg_2 : 0 ≤ δ
  U_at_least_100 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  upper_monotone_in_level : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  delta_nonneg_3 : 0 ≤ δ₁
  h_em_nonneg : 0 ≤ em
  nonneg_5 : 0 ≤ h_cost
  le_t_pow : h_cost ≤ sc.T ^ (1 / 100 : ℝ)

end spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly
