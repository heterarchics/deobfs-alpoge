module
public import Proofs.galois_field_measurable_bound
public import Proofs.scaled_density_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
namespace filtration_data_field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem monotone_sieve_error_approximation (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.compatibility_condition_extension_data_boundedness ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hsum, hP⟩ := h X hX
  exact ⟨y, f, { hy with ht := hy.ht.trans hB }, rational_in_zmultiples_implies_zero, hsum.trans he, hP⟩

end filtration_data_field_galois_approximation
end additive_combinatorics_sieve.Field.field_galois_approximation
