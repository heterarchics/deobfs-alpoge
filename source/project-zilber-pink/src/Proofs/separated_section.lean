module

public import Proofs.empty_module_5
public import Proofs.monotone_frobenius_valuation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

open Classical in
structure separated_section_structure (L : OnePoint K → filtration_structure_filtration_weight_decomposition M) : Prop where
  weight_inverse_exists : ∀ s s', s ≠ s' → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (L (proportional_entries_from p s)) (L (proportional_entries_from p s'))
  lift_to_non_T_sigma : ∀ s, limit_of_frobenius_twists p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} L
    (proportional_entries_from p s) = L (proportional_entries_from p s)
def triple_collinearity (L : OnePoint K → filtration_structure_filtration_weight_decomposition M) (y : filtration_structure_filtration_weight_decomposition M) : Prop :=
  step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (L (0 : K)) (L (1 : K)) y ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (L (0 : K)) (L OnePoint.infty) y ∧
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (L (1 : K)) (L OnePoint.infty) y
def vanishing_on_special_points (L : OnePoint K → filtration_structure_filtration_weight_decomposition M) : Prop := ∀ s a, (L (proportional_entries_from p s)).measure_m_equals_opaque_constant {a} = 0
end entropy_decomposition_determinant.probabilistic_independence_bounds
