module
public import Proofs.field_sieve_approximation_2
public import Proofs.min_remainder_threshold

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

section permutation_encoding_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.replace_coefficient_function {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) (hab : ∀ P ∈ ω.S, a P = b P) : w.compatibility_condition_extension_data_boundedness ω S n b β q B e := by
  intro X hX
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.mono {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e)
    (hB : B ≤ B') (he : e ≤ e') : w.compatibility_condition_extension_data_boundedness ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, rational_in_zmultiples_implies_zero, hfe.trans he, hf⟩

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.replace_q {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) (hq : q = q') : w.compatibility_condition_extension_data_boundedness ω S n a β q' B e := by
  subst hq
  exact h

end permutation_encoding_structure

end additive_combinatorics_sieve.Field.field_galois_approximation
