module

public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound
public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

structure sieve_data_structure_multidimensional_sieve (c : ℕ) (sc : sieve_parameter_context) (g : Parameters) {Pl h_pl_type σ : Type} [Fintype σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) (H : ℝ) : Prop where
  prime : q₀.Prime
  prime_norm_leq_threshold : (q₀ : ℝ) ≤ sc.T
  weight_formula_mid_range : l + L ≤ g.K
  exp_ceil_log_over_eta_bound : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  depth : m ≤ sc.n
  iterative_join : ∀ α, decreasing_truncated_sequence_prop m (st α)
  le_one : ∀ α j μ, st α j μ ≤ 1
  tiles : ∀ α, g.consistent_weighting (st α)
  supp : ∀ α j μ, st α j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.pairing_map i
  span_abbrev : st_monotone_gap_condition e st
  n_at_least_eight : ∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α
  q_lower_bound : ∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α
  q_lower_bound_4 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α
  log_q_bound_4 : ∀ α, Real.log (Q α) ≤ sc.T / 100
  j_n_bound : h_j_n_bound_condition e Q (H * (g.β * sc.T) ^ c) 1
  H_at_least_one : 1 ≤ H
  h_log_bound_128 : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)
  card_le : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)

end spectral_character_approximation.global_zeta_properties
