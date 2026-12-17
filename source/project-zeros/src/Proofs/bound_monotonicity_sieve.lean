module
public import Proofs.field_sieve_hypotheses
public import Proofs.galois_field_measurable_bound
public import Proofs.field_galois_approximation_2
public import Proofs.sieve_weight_log_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
namespace sieve_sum_log_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem monotone_in_B_e {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {B B' e e' : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.compatibility_condition_extension_data_boundedness ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

end sieve_sum_log_bounds
end additive_combinatorics_sieve.Field.field_galois_approximation
