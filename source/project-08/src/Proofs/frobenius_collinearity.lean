module

public import Proofs.empty_module_16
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
structure separated_frobenius_compatible (L : OnePoint K → weight_support_and_adic_conditions M) : Prop where
  H_dominates_image : ∀ s s', s ≠ s' → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (L (onepoint_embedding_zmodp_to_k p s)) (L (onepoint_embedding_zmodp_to_k p s'))
  lift_to_non_T_sigma : ∀ s, limit_of_frobenius_twists p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} L (onepoint_embedding_zmodp_to_k p s) = L (onepoint_embedding_zmodp_to_k p s)
def triple_collinearity (L : OnePoint K → weight_support_and_adic_conditions M) (y : weight_support_and_adic_conditions M) : Prop :=
  step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (L (0 : K)) (L (1 : K)) y ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (L (0 : K)) (L OnePoint.infty) y ∧
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (L (1 : K)) (L OnePoint.infty) y
def vanishing_on_special_points (L : OnePoint K → weight_support_and_adic_conditions M) : Prop := ∀ s a, (L (onepoint_embedding_zmodp_to_k p s)).C_measure_equals {a} = 0
end entropy_decomposition_determinant.probabilistic_independence_bounds
