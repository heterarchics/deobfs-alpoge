module
public import Proofs.witt_frobenius_valuation_sets

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def lattice_point_volume_comparison : Prop :=
  ∀ (N : ℕ) (w : Fin N → ℝ) (X : Finset (Fin N)) (E V : ℝ), (∀ j, 0 < w j) →
    (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E}).toReal ≤
      ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E}.ncard : ℝ) ∧
    ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E ∧ ∑ j ∈ X, w j * m j < V}.ncard : ℝ) ≤
      (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E + ∑ j, w j ∧
        ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j}).toReal

def exact_simplex_volume_formula : Prop :=
  ∀ (n : ℕ) (w : Fin (2 * n - 1) → ℝ) (X : Finset (Fin (2 * n - 1))) (E V : ℝ), 1 ≤ n → (∀ j, 0 < w j) →
    X.card = n → 0 < E → 0 ≤ V → V ≤ E →
    (MeasureTheory.volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E ∧
        ∑ j ∈ X, w j * u j < V}).toReal =
      E ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ j, w j) * binomial_tail_sum_diophantine_approximation_bounds_3 n (V / E) ∧
    (MeasureTheory.volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E}).toReal =
      E ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ j, w j)

end bounded_height_framework.diophantine_approximation_bounds_2
