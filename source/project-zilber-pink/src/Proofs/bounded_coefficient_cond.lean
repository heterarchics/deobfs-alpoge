module
public import Proofs.modular_assignment_setup

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def bounded_coefficient_condition_additive_combinatorics_sieve {σ : Type} [Fintype σ] (ω : prime_weight_structure) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ P ∈ ω.S, (∀ α, decreasing_truncated_sequence_prop n (a P α)) ∧ ∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S

end additive_combinatorics_sieve
