module

public import Proofs.galois_valuation_combining

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L)

def large_sieve_condition {σ : Type} [Fintype σ] [DecidableEq σ] {sc : sieve_parameter_context} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.valuation_lifting sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, product_finite_type → vec_mod_q w.D (q α), uniform_random_variable (fun o α => X α o) →
    w.approximation_sequence (w.product_over_indexed_galois_families J X) R D (ε * Real.sqrt (Fintype.card σ))

end spectral_character_approximation
