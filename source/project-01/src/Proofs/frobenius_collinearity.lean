module

public import Proofs.empty_module_9
public import Proofs.weight_shift_construction

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

open Classical in
structure separated_frobenius_compatible (L : OnePoint K → bounded_height_hom_structure M) : Prop where
  H_dominates_image : ∀ s s', s ≠ s' → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (L (ratio_in_field p s)) (L (ratio_in_field p s'))
  lift_to_non_T_sigma : ∀ s, limit_of_frobenius_twists p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} L (ratio_in_field p s) = L (ratio_in_field p s)
def triple_collinearity (L : OnePoint K → bounded_height_hom_structure M) (y : bounded_height_hom_structure M) : Prop :=
  step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (L (0 : K)) (L (1 : K)) y ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (L (0 : K)) (L OnePoint.infty) y ∧
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (L (1 : K)) (L OnePoint.infty) y
def vanishing_on_special_points (L : OnePoint K → bounded_height_hom_structure M) : Prop := ∀ s a, (L (ratio_in_field p s)).ad_equiv_t_scalar_action {a} = 0
end entropy_decomposition_determinant.probabilistic_independence_bounds
