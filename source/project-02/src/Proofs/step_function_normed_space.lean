module

public import Proofs.metric_space_step_function
public import Proofs.normed_cone_structure_laws
import Proofs.inner_product_integral_identities

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
theorem quasi_convex_implies_geodesic : katet_metric_space (step_function_structure_entropy_decomposition_determinant L) := inner_product_integral_identities.quasi_convex_implies_geodesic
instance : katet_metric_space (step_function_structure_entropy_decomposition_determinant L) := quasi_convex_implies_geodesic
theorem scalar_one_action_id (x : step_function_structure_entropy_decomposition_determinant L) : loc_scale 1 x = x := by ext a; simp [scale_step_eq_div]
theorem mul_distributes (s t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : loc_scale (s * t) x = loc_scale s (loc_scale t x) := inner_product_integral_identities.mul_distributes s t x
theorem scalar_zero_is_constant_zero (x : step_function_structure_entropy_decomposition_determinant L) : loc_scale 0 x = const 0 := by ext a; simp [scale_step_eq_div]
theorem dist_smul_smul_inner_product_integral_identities_2 (t : ℝ≥0) (x y : step_function_structure_entropy_decomposition_determinant L) : dist (loc_scale t x) (loc_scale t y) = t * dist x y := inner_product_integral_identities.dist_smul_smul_inner_product_integral_identities_2 t x y
theorem dist_smul_smul_same_point (s t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist (loc_scale s x) (loc_scale t x) = |(s:ℝ) - t| * dist x (const 0) := inner_product_integral_identities.dist_smul_smul_same_point s t x
instance : normed_smul_metric_space (step_function_structure_entropy_decomposition_determinant L) where
  zero := const 0
  smul := loc_scale
  one_smul := scalar_one_action_id
  mul_smul := mul_distributes
  zero_smul' := scalar_zero_is_constant_zero
  ultrametric_quotient_smul_dist := dist_smul_smul_inner_product_integral_identities_2
  dist_smul_eq := dist_smul_smul_same_point
theorem ultrametric_quotient_zero_mk : (0 : step_function_structure_entropy_decomposition_determinant L) = const 0 := rfl
theorem admissible_smul_unfold (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : t • x = loc_scale t x := rfl
theorem zero_step_eq_ite (a : ℝ) : (0 : step_function_structure_entropy_decomposition_determinant L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl
theorem smul_step_eq_step_div {t : ℝ≥0} (ht : t ≠ 0) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : (t • x).step a = x.step (a / t) := ite_eq_right ht
open normed_smul_metric_space
def is_orthogonal_pair (x x' : step_function_structure_entropy_decomposition_determinant L) : Prop := x ⊞₂ x' = 0
def is_orthogonal_at_level (x x' : step_function_structure_entropy_decomposition_determinant L) (S : L) : Prop := inner_product_form (is_unit_of_is_unit_submodule S) x + inner_product_form (is_unit_of_is_unit_submodule S) x' = 0
def is_fixed_by_group_element (x x' z : step_function_structure_entropy_decomposition_determinant L) : Prop := ∀ a, is_orthogonal_at_level x x' (z.step a)
structure pairwise_orthogonality {J : Type} (x x' : J → step_function_structure_entropy_decomposition_determinant L) : Prop where
  H_dominates_image : ∀ j, is_orthogonal_pair (x j) (x' j)
  step_bound_transfer : ∀ i j, is_fixed_by_group_element (x i) (x' i) (x j) ∧ is_fixed_by_group_element (x i) (x' i) (x' j)
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
