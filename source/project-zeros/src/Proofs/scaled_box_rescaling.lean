module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

structure hypotheses (ce c : ℕ) (Θ B x : ℝ) (sc : sieve_parameter_context) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
    (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ cost_structure h_cost em : ℝ) : Prop where
  transcendental_adjoin_dedekind_finite : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h
  step : threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1)))
  beta_pos_x : 0 < β
  beta_bound_4 : β ≤ 1 / 500
  h_eta_pos_4 : 0 < η
  eta_bound_7 : η ≤ 1 / 10000
  h_r_ge_one_2 : 1 ≤ r
  depth : exponential_growth_condition η m g
  shift_join : ∀ α k, exp_approximation_condition η β k → r ≤ g α k
  k_nonpositive : k₀ ≤ 0
  m_leq_D_n : (m : ℝ) ≤ sc.n
  exp_neg_keta_le_three_pow : Real.exp (-(k₀ * η)) ≤ Θ
  q1_t_pow_le_q : (q₁ : ℝ) * sc.T ^ 10 ≤ q
  quad_form_bound : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁
  log_q_le_t : Real.log q ≤ Θ
  h_one_le_r : 1 ≤ R
  theta_K_power_le_T : R ≤ Θ
  nonempty : Nonempty σ₀
  r_le : (r : ℝ) ≤ sc.n
  cost_structure_2 : cost_structure = sc.T ^ (1 / 1000 : ℝ)
  nonneg_D_when_N_zero : 0 ≤ D
  d_le_h_t : D ≤ h * sc.T
  offset_nonneg : 0 ≤ o
  bound_20beta_times_pow : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  delta_nonneg_2 : 0 ≤ δ
  U_at_least_100 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  upper_monotone_in_level : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  delta_nonneg_3 : 0 ≤ δ₁
  h_em_nonneg : 0 ≤ em
  nonneg_5 : 0 ≤ h_cost
  error_nonnegativity : 0 ≤ e
  linear_log_cubic_bound : e ≤ 1
  le_t_pow : h_cost ≤ sc.T ^ (1 / 100 : ℝ)

def scaled_box_rescaling {w : main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] (q₁ : ℕ) [NeZero q₁]
    (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : σ => q)) : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : σ => q) :=
  approximation_data_field_sieve_construction.smul 10 (push_product_fst_snd (1 / 10) (fun _ : σ => q₁) y)

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2
