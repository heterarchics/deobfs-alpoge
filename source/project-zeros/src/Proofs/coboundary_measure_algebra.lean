module

public import Proofs.dense_module_construction
public import Proofs.independent_uniform_measure
public import Proofs.normed_cone_structure_2
import Proofs.finset_sum_pair_ops
import Proofs.equidistribution_independence
import Proofs.approximation_independence
import Proofs.inner_product_normed_cone
import Proofs.kernel_equivariance_local
import Proofs.shift_weight_linearity

@[expose] public section

open scoped NNReal
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Γ : Type}

private theorem coboundary_box_sum_zero {B : partition_block} {X : product_finite_type → Γ} (hB : B.Is X) : kernel_quotient_path_construction W X ⊞₂ B.tag_negate W = 0 := by
  rw [← partition_block.Is.top (W := W) hB, op_commutativity]
  exact modular_pair_constructions.add_top_eq_zero B

theorem coboundary_measure_membership {B : partition_block} {X : product_finite_type → Γ} (hB : B.Is X) {y : W.M.F} (hy : stabilizer_of_coloring X y) :
    valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W X) (B.tag_negate W) y := by
  have h := modular_pair_constructions.top_apply_eq (W := W) (modular_pair_constructions.is_implies_measurable hB hy)
  rwa [partition_block.Is.top (W := W) hB] at h

theorem coboundary_measure_membership_alt {B : partition_block} {X : product_finite_type → Γ} (hB : B.Is X) {y : W.M.F} (hy : B.twisted_all_steps_in_complement W y) :
    valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W X) (B.tag_negate W) y := by
  have h := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition (partition_block.top_relation (W := W) B)).1 (partition_block.separation_under_open_subset hy)
  rwa [partition_block.Is.top (W := W) hB] at h

theorem coboundary_measure_closed_under_box_sum {B : partition_block} {X : product_finite_type → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W X) (B.tag_negate W) α) (hβ : valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W X) (B.tag_negate W) β) :
    valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W X) (B.tag_negate W) (α ⊞₂ β) := by
  exact valid_params_probabilistic_independence_bounds.box (coboundary_box_sum_zero hB) hα hβ

theorem coboundary_measure_linearity {B : partition_block} {X : product_finite_type → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W X) (B.tag_negate W) α) (hβ : valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W X) (B.tag_negate W) β) (t : ℝ≥0) :
    inner_product_form α (β ⊞₂ t • kernel_quotient_path_construction W X) = inner_product_form α β + t * inner_product_form α (kernel_quotient_path_construction W X) := by
  exact valid_params_probabilistic_independence_bounds.weight_shift_linearity (coboundary_box_sum_zero hB) hβ hα t

theorem coboundary_measure_distance_invariant {B : partition_block} {X : product_finite_type → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W X) (B.tag_negate W) α) (hβ : valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W X) (B.tag_negate W) β) (t : ℝ≥0) :
    dist (α ⊞₂ t • kernel_quotient_path_construction W X) (β ⊞₂ t • kernel_quotient_path_construction W X) = dist α β := by
  exact valid_params_probabilistic_independence_bounds.op_lipschitz (antipodal_smul (coboundary_box_sum_zero hB) t) (hα.relation_smul_left t) (hβ.relation_smul_left t)

end spectral_character_approximation.truncation_cone_approximation
