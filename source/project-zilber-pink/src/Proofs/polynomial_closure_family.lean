module

public import Proofs.pi_map_submodule_rank
public import Proofs.resultant_ring_map

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

abbrev compatible_family_truncated_gauge_approximation (M : finite_strict_complete_distance.{0} K) := ∀ e : ℕ, M.Sub (Fin e)
def compatible_family_truncated_gauge_approximation.is_stable_under_polynomials (a : compatible_family_truncated_gauge_approximation M) : Prop := ∀ α β e, (a e).map (bidiagonal_matrix α β e) ≤ a (e + 1)
def compatible_family_truncated_gauge_approximation.truncation_cone_approximation (a : compatible_family_truncated_gauge_approximation M) : Prop := ∀ α β e, (α, β) ≠ 0 → (a (e + 1)).preimage_2 (bidiagonal_matrix α β e) = a e
def compatible_family_truncated_gauge_approximation.polynomial_closure_of_family (a : compatible_family_truncated_gauge_approximation M) : compatible_family_truncated_gauge_approximation M := fun e =>
  ⨆ (m : ℕ) (l : Fin m → K × K) (_ : ∀ i, l i ≠ 0),
    (a (e + m)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m))
def one_point_case_split_teichmuller_lift_aggregation (K : Type) [Field K] (q r e : ℕ) : Matrix (Fin ((e + q - 1 - r) / q)) (Fin e) K :=
  fun j i => if (i : ℕ) = q * j + r then 1 else 0
def compatible_family_truncated_gauge_approximation.pull (q : ℕ) (a : compatible_family_truncated_gauge_approximation M) : compatible_family_truncated_gauge_approximation M := fun e => ⨅ r : Fin q, (a _).preimage_2 (one_point_case_split_teichmuller_lift_aggregation K q r e)
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
