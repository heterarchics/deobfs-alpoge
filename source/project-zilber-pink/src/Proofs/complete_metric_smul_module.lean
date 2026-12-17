module

public import Proofs.metric_space_integral_dist
public import Proofs.normed_cone_structure
import Proofs.inner_product_integral_identities

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem L_is_katet_metric_space : katet_metric_space (step_function_structure_entropy_decomposition_determinant L) := inner_product_integral_identities.L_is_katet_metric_space

instance : katet_metric_space (step_function_structure_entropy_decomposition_determinant L) := L_is_katet_metric_space

theorem scale_one (x : step_function_structure_entropy_decomposition_determinant L) : scaling 1 x = x := inner_product_integral_identities.scale_one x

theorem smul_mul_smul_2 (s t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : scaling (s * t) x = scaling s (scaling t x) :=
  inner_product_integral_identities.smul_mul_smul_2 s t x

theorem smul_zero_const (x : step_function_structure_entropy_decomposition_determinant L) : scaling 0 x = const 0 := inner_product_integral_identities.smul_zero_const x

theorem dist_smul_smul_orthogonal_pair_lattice_steps (t : ℝ≥0) (x y : step_function_structure_entropy_decomposition_determinant L) : dist (scaling t x) (scaling t y) = t * dist x y :=
  inner_product_integral_identities.dist_smul_smul_orthogonal_pair_lattice_steps t x y

theorem dist_smul_same_point (s t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist (scaling s x) (scaling t x) = |(s:ℝ) - t| * dist x (const 0) :=
  inner_product_integral_identities.dist_smul_same_point s t x

instance : normed_smul_metric_space (step_function_structure_entropy_decomposition_determinant L) where
  zero := const 0
  smul := scaling
  one_smul := scale_one
  mul_smul := smul_mul_smul_2
  zero_smul' := smul_zero_const
  dist_smul_eq_mul_dist_v2 := dist_smul_smul_orthogonal_pair_lattice_steps
  dist_smul_eq := dist_smul_same_point

theorem zero_eq_const_zero : (0 : step_function_structure_entropy_decomposition_determinant L) = const 0 := rfl

theorem smul_eq_smul_def (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : t • x = scaling t x := rfl

theorem zero_step_in_distinguished_subset (a : ℝ) : (0 : step_function_structure_entropy_decomposition_determinant L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl

theorem smul_step_eq_apply {t : ℝ≥0} (ht : t ≠ 0) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : (t • x).step a = x.step (a / t) :=
  scaling_step_value ht x a

open normed_smul_metric_space
def is_orthogonal_pair (x x' : step_function_structure_entropy_decomposition_determinant L) : Prop := x ⊞₂ x' = 0
def is_orthogonal_at_level (x x' : step_function_structure_entropy_decomposition_determinant L) (S : L) : Prop := fin_sum_inclusion (lift_equiv S) x + fin_sum_inclusion (lift_equiv S) x' = 0
def good_matrix_predicate (x x' z : step_function_structure_entropy_decomposition_determinant L) : Prop := ∀ a, is_orthogonal_at_level x x' (z.step a)
structure pairwise_orthogonality {J : Type} (x x' : J → step_function_structure_entropy_decomposition_determinant L) : Prop where
  weight_inverse_exists : ∀ j, is_orthogonal_pair (x j) (x' j)
  transitive_via : ∀ i j, good_matrix_predicate (x i) (x' i) (x j) ∧ good_matrix_predicate (x i) (x' i) (x' j)
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
