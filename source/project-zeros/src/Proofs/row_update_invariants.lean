module

public import Proofs.lattice_eval_orthogonal

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L] {n n' m m' x z : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair n n')
include h

theorem eq_norm_x : norm_from_origin n' = norm_from_origin n := (antipodal_properties h).1
theorem choice_implies_existence (hz : good_matrix_predicate n n' z) : valid_params_probabilistic_independence_bounds n n' z := h.witness_equivalence_under_condition.1 hz
theorem zeta_triple_ordering_one (hz : 0 ≤ inner_product_form z n + inner_product_form z n') : good_matrix_predicate n n' z :=
  h.witness_equivalence_under_condition.2 ((h.determinant_increases_distance z).antisymm hz)
theorem pairing_antisymmetry_row_update_invariants (hz : good_matrix_predicate n n' z) : inner_product_form z n' = -inner_product_form z n :=
  eq_neg_of_add_eq_zero_right (h.choice_implies_existence hz)
theorem linear_additivity_under_row_update_invariant (hx : good_matrix_predicate n n' x) (hz : good_matrix_predicate n n' z) (t : ℝ≥0) :
    inner_product_form z (x ⊞₂ t • n) = inner_product_form z x + t * inner_product_form z n := by
  rw [(h.smul t).additive_pairing (h.mirror_smul_pair hx t) (h.mirror_smul_pair hz t), inner_smul_right_normed_cone_structure]
theorem box (hm : is_orthogonal_pair m m') (h₁ : good_matrix_predicate n n' m) (h₂ : good_matrix_predicate n n' m') : is_orthogonal_pair (m ⊞₂ n) (m' ⊞₂ n') :=
  (relation_pair_compatibility h hm (h.choice_implies_existence h₁) (h.choice_implies_existence h₂)).1
theorem relation_additive_row_update_invariants (hm : is_orthogonal_pair m m') (h₁ : good_matrix_predicate n n' m) (h₂ : good_matrix_predicate n n' m') (hz : good_matrix_predicate n n' z)
    (hz' : good_matrix_predicate m m' z) : good_matrix_predicate (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.box hm h₁ h₂).witness_equivalence_under_condition.2 ((relation_pair_compatibility h hm (h.choice_implies_existence h₁) (h.choice_implies_existence h₂)).2 z (h.choice_implies_existence hz)
    (hm.choice_implies_existence hz'))
end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair
