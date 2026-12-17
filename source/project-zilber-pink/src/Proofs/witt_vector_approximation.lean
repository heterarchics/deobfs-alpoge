import Proofs.witt_operator_conjecture
import Proofs.witt_teichmuller_approx

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def witt_vector_col_matrix {A : Type} (r : A → witt_vector_over_Zp p) : Matrix Unit A (witt_vector_over_Zp p) := Matrix.of fun _ => r

def witt_teichmuller_sum_witt_vector_fundamentals {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → positive_valuation_set p) : A → witt_vector_over_Zp p :=
  ∑ l, Pi.single (k l) ((p : witt_vector_over_Zp p) ^ c l * WittVector.teichmuller p (t l))

def multivariate_witt_vector_approximation (ξ : encoding_function_type W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A] [DecidableEq L]
    [DecidableEq N] (Z : A → saturation_set → ZMod (p ^ n)) (V : N × L → saturation_set → ZMod (p ^ n)) (k : L → A) (c : L → ℕ)
    (t : L → positive_valuation_set p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (witt_vector_col_matrix (Sum.elim 0 fun q => if q.1 = i then 1 else 0)) (Pi.single ((), j) 1) ⊞₂
    probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ fun l => ξ (Sum.elim Z V)
      (witt_vector_col_matrix (Sum.elim (Pi.single (k l) ((p : witt_vector_over_Zp p) ^ c l * WittVector.teichmuller p (t l))) (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def indicator_matrix_construction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (κ : ℝ),
    encoding_properties ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → saturation_set → ZMod (p ^ n)) (N L : ℕ)
      (V : Fin (N + 1) × Fin L → saturation_set → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → positive_valuation_set p) (j : Fin n),
      proper_analytic_action_data (fun ω α => Sum.elim Z V α ω) → matrix_factorization_of_submodule (witt_vector_col_matrix (witt_teichmuller_sum_witt_vector_fundamentals k c t)) →
      dist (ξ Z (witt_vector_col_matrix (witt_teichmuller_sum_witt_vector_fundamentals k c t)) (Pi.single ((), j) 1))
          (probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • multivariate_witt_vector_approximation ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

def main_theorem_implication_chain_witt_vector_fundamentals : Prop := witt_vector_teichmuller_approximation → indicator_matrix_construction → witt_vector_character_sum →
  universally_quantified_predicate fun S U lam m => level_comparison S U lam m two_column_witt_vector → level_comparison S U lam m fun _ => True

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
