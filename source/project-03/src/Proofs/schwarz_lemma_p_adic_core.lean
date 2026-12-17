import Proofs.tower_height_recursive_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

def galois_ring_of_integers : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], scaled_recursive_bound d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : computable_with_exp_bound K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ scaled_recursive_bound d n M) →
        Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) (indicator_function_graded_ideal_witt_constructions T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval z (Ξ l)) (indicator_function_graded_ideal_witt_constructions T) θ'

def monotone_bounded_growth_condition : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → recursive_bound l M ≤ recursive_bound l' M') ∧
  ∀ l M, recursive_bound l M ≤ (8 * M + 8) ^ (3 ^ l)

end bounded_height_framework.hilbert_nullstellensatz_core
