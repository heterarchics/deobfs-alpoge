module

public import Proofs.lattice_eval_norm_properties

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L] {n n' m m' x z : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair n n')
include h

theorem F_variance_equals_norm : norm_from_origin n' = norm_from_origin n := (dist_zero_characterization h).1
theorem index_map_fin3_to_fin7 (hz : is_fixed_by_group_element n n' z) : sieve_parameter_conditions n n' z := h.mirror_eq_alternate_char.1 hz
theorem zeta_map_compl_le_sup (hz : 0 ≤ inner_product_form z n + inner_product_form z n') : is_fixed_by_group_element n n' z := (h.step_decomposition_iff z).2 (le_antisymm (h.mirror_inner_product_nonpos z) hz)
theorem relation_implies_negation (hz : is_fixed_by_group_element n n' z) : inner_product_form z n' = -inner_product_form z n := eq_neg_of_add_eq_zero_right (h.index_map_fin3_to_fin7 hz)
theorem linear_additivity_under_row_update_invariant (hx : is_fixed_by_group_element n n' x) (hz : is_fixed_by_group_element n n' z) (t : ℝ≥0) :
    inner_product_form z (x ⊞₂ t • n) = inner_product_form z x + t * inner_product_form z n := by
  rw [(h.smul t).inner_add_le_right (h.mirror_smul_pair hx t) (h.mirror_smul_pair hz t), bregman_smul_right]
theorem box (hm : is_orthogonal_pair m m') (h₁ : is_fixed_by_group_element n n' m) (h₂ : is_fixed_by_group_element n n' m') : is_orthogonal_pair (m ⊞₂ n) (m' ⊞₂ n') :=
  (box_product_relation h hm (h.index_map_fin3_to_fin7 h₁) (h.index_map_fin3_to_fin7 h₂)).1
theorem triple_relation_sum_preservation (hm : is_orthogonal_pair m m') (h₁ : is_fixed_by_group_element n n' m) (h₂ : is_fixed_by_group_element n n' m') (hz : is_fixed_by_group_element n n' z)
    (hz' : is_fixed_by_group_element m m' z) : is_fixed_by_group_element (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.box hm h₁ h₂).mirror_eq_alternate_char.2 ((box_product_relation h hm (h.index_map_fin3_to_fin7 h₁) (h.index_map_fin3_to_fin7 h₂)).2 z (h.index_map_fin3_to_fin7 hz) (hm.index_map_fin3_to_fin7 hz'))

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair
