module

public import Proofs.equivariant_matroid_morphism
public import Proofs.admissible_valuation_limit
public import Proofs.val_preserving_map_projection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime]
theorem inverse_power_nonzero_probabilistic_independence_bounds_2 (j : ℕ) : ((p : ℝ≥0) ^ j)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
def choose_valuation_data {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) : matrix_step_filtration_foundations.pair_with_step_bound M :=
  (pairing_extension h (inverse_power_nonzero_probabilistic_independence_bounds_2 p j) θ (ϱ * p ^ j)).choose
def meet_step_sub (e : matrix_step_filtration_foundations.pair_with_step_bound M) (m : ℤ) : M.Sub Unit := e.z.step m ⊓ e.z'.step (-m)
structure compatible_triple (e c : matrix_step_filtration_foundations.pair_with_step_bound M) (cs : ℤ → matrix_step_filtration_foundations.pair_with_step_bound M) : Prop where
  step_bound_transfer : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' c.z ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' c.z'
  eq : ∀ m t, c.z.step t ⊓ meet_step_sub e m = (cs m).z.step t ⊓ meet_step_sub e m ∧
    c.z'.step t ⊓ meet_step_sub e m = (cs m).z'.step t ⊓ meet_step_sub e m
structure paired_relation (α α' β β' : M.F) : Prop where
  orthogonality_pair : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α'
  orthogonal_pair : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair β β'
  step_bound_transfer : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels α α' β ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels α α' β'

end entropy_decomposition_determinant.probabilistic_independence_bounds
