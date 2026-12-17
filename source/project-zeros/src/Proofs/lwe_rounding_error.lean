module

public import Proofs.zmod_sieve_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def lwe_rounding_error_bound (sc : sieve_parameter_context) {σ : Type} [Fintype σ] [DecidableEq σ] (p : σ → ℕ → ℝ → ℝ≥0) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (lo U δ : ℝ) : Prop :=
  ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) →
    ∀ J : ∀ α, w.field_sieve_data sc (Q α) (p α),
      Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) y (δ * Real.sqrt (Fintype.card σ))

end spectral_character_approximation.zmod_equidistribution_main
