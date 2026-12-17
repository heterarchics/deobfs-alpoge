import Proofs.witt_vector_submodule

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

def parameterized_paulson_type (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (witt_vector_over_Zp p)) (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (tree_truncation_data.iterated_frobenius (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : witt_vector_over_Zp p)) (Ξ l)) (indicator_function_graded_ideal_witt_constructions T) (θ' + θ)) →
      ∀ z : Fin d → witt_vector_over_Zp p,
        Q ∈ comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (tree_truncation_data.iterated_frobenius (fun l => n - dep l) fun l => eval z (Ξ l)) (indicator_function_graded_ideal_witt_constructions T) θ'

abbrev paulson_type_abbreviation : Prop := parameterized_paulson_type scaled_recursive_bound

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
