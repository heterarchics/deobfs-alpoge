module

public import Proofs.pi_submodule_lattice
public import Proofs.matrix_ring_homomorphism

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

abbrev good_tuple_structure_truncated_gauge_approximation (M : finite_strict_complete_distance.{0} K) := ∀ e : ℕ, M.Sub (Fin e)
def good_tuple_structure_truncated_gauge_approximation.is_stable_under_polynomials (a : good_tuple_structure_truncated_gauge_approximation M) : Prop := ∀ α β e, (a e).map (bidiagonal_matrix α β e) ≤ a (e + 1)
def good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation (a : good_tuple_structure_truncated_gauge_approximation M) : Prop := ∀ α β e, (α, β) ≠ 0 → (a (e + 1)).reindex_T (bidiagonal_matrix α β e) = a e
def good_tuple_structure_truncated_gauge_approximation.polynomial_closure_of_family (a : good_tuple_structure_truncated_gauge_approximation M) : good_tuple_structure_truncated_gauge_approximation M := fun e =>
  ⨆ (m : ℕ) (l : Fin m → K × K) (_ : ∀ i, l i ≠ 0),
    (a (e + m)).reindex_T (poly_shift_matrix (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m))
def matrix_selector (K : Type) [Field K] (q r e : ℕ) : Matrix (Fin ((e + q - 1 - r) / q)) (Fin e) K :=
  fun j i => if (i : ℕ) = q * j + r then 1 else 0
def good_tuple_structure_truncated_gauge_approximation.pull (q : ℕ) (a : good_tuple_structure_truncated_gauge_approximation M) : good_tuple_structure_truncated_gauge_approximation M := fun e => ⨅ r : Fin q, (a _).reindex_T (matrix_selector K q r e)
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
