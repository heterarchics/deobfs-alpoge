module
public import Proofs.step_count_height_bounds
public import Proofs.admissible_function_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

structure main_hypothesis_bundle_main_sieve_estimate (c : ℕ) (Θ : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ]
    [DecidableEq Φ] (k₀ : ℤ) (z lo U h_real_value US zc δ δ₁ o e Λ : ℝ) : Prop where
  env : canonical_submodule_pair.filter_condition_structure c Θ sc h η (Fintype.card (integral_section_main Φ β r))
  ceiling_step_bound : (ceiling_step_count β r : ℝ) ≤ Θ
  kappa_z_bound : z ≤ Θ
  exp_neg_keta_le_three_pow : Real.exp (-(k₀ * η)) ≤ Θ
  inv_beta_le_theta : 1 / β ≤ Θ
  r_le : r ≤ sc.n
  theorem_sieve_with_prime_q0 : canonical_submodule_pair.zeta_root_condition w sc h η r k₀ (log_two_over_eta_ceil η) h_real_value US zc
  bound_le_lo : h_real_value ≤ lo
  bound_by_t_pow : h_real_value ≤ sc.T ^ (1 / 2000 : ℝ)
  u_upper_bound : U + 30 * Real.log sc.T ≤ US
  us_le_sc_bound : US ≤ sc.T ^ (1 / 1000 : ℝ)
  U_at_least_100 : z + 20 * Real.log sc.T + sc.T ^ (1 / 2000 : ℝ) ≤ U
  base_log_h_leq_log_hT : Real.log h ≤ sc.T ^ (1 / 4000 : ℝ)
  parameter_bound_2 : h_real_value + 2 * sc.T ^ (1 / 4000 : ℝ) + 40 * Real.log sc.T ≤ US
  card_le : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ)
  theta_sq_bound_3 : h_real_value ≤ Θ ^ 2
  delta_nonneg_2 : 0 ≤ δ
  delta_nonneg_3 : 0 ≤ δ₁
  offset_nonneg : 0 ≤ o
  error_nonnegativity : 0 ≤ e
  lam_nonneg : 0 ≤ Λ

theorem main_hypothesis_bundle_main_sieve_estimate.mono {c c' : ℕ} {Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U h_real_value US zc δ δ₁ o e Λ : ℝ} (hc : c ≤ c')
    (hR : main_hypothesis_bundle_main_sieve_estimate c' Θ w sc h η β r Φ k₀ z lo U h_real_value US zc δ δ₁ o e Λ) :
    main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc δ δ₁ o e Λ :=
  { hR with env := canonical_submodule_pair.filter_condition_structure.mono hc hR.env }

end spectral_character_approximation.main_sieve_estimate
