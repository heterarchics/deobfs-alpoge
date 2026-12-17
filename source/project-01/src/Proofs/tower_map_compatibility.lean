import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.step_diff_embedding_bounds
import Proofs.lattice_ball_norm_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (indicator_nonneg_real primrec_fst_of_tuple)
open bounded_height_framework_2.E (integer_valued_function exists_nonvanishing_homogeneous transformed_process)
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

private theorem tow_compatible_with_wrap {A : masking_structure} (g : exists_renaming_subgroup) (T : A.M.Sub Unit) :
    A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) = step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (A.act_on_subgroup g T) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [A.toadmissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes]
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
  split_ifs <;> simp [masking_structure.act_on_subgroup]

private theorem action_commutes_with_projection_main_implication_chain_2 {A : masking_structure} (g : exists_renaming_subgroup) (y : A.M.F) :
    A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y.shift_by_neg_mean = (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y).shift_by_neg_mean := by
  show A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g (y.is_unit_translation (-y.step_mean)) =
    (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y).is_unit_translation (-(A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y).step_mean)
  rw [A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_translation, A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action]

private theorem group_action_preimage_image_eq_self {A : masking_structure} (g : exists_renaming_subgroup) (S : A.M.Sub Unit) : A.act_on_subgroup g (A.act_on_subgroup g⁻¹ S) = S := by
  simp only [masking_structure.act_on_subgroup]
  rw [← A.H_det_one.mul g g⁻¹ Unit S, mul_inv_cancel, A.H_det_one.one]

theorem main_result_103 : prop_alias_subvariety_intersection_bound := by
  intro A C J c nat_equiv_unit_finsupp eL eg q Λ p g x x' S K iterated_power_tower_bounded_height_finiteness hS hK hp left_kernel_of_one_minus_eps hc hx' hU hL hg
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
  have main_implication_29 : A.act_on_subgroup g (A.act_on_subgroup g⁻¹ S) = S := group_action_preimage_image_eq_self g S
  have submodule_closure_2 : A.sub_module_closure_inductive (A.act_on_subgroup g⁻¹ S) := hS.H_det_one g⁻¹
  have symplectic_action_implies_matrix_en := (iterated_power_tower_bounded_height_finiteness.val_from_cols_superadditive_inequality q p S K hS hK).2
  have h_apply_sup := hU (S ⊔ K) (Or.inl rfl)
  have h_u_apply := hU (S ⊓ K) (Or.inr rfl)
  have def_index_map := hL K
  have h_witt_vector_8 := hL (A.act_on_subgroup g⁻¹ S)
  have h_inv_submodule_2 := (iterated_power_tower_bounded_height_finiteness.inv q g p).1 _ submodule_closure_2
  have h_inv_submodule := (iterated_power_tower_bounded_height_finiteness.inv q g Λ).1 _ submodule_closure_2
  rw [main_implication_29] at h_inv_submodule_2 h_inv_submodule
  have hgp : (A.prime_subgroup q).atom_2 (g • p) = 0 := by rw [(A.degree_scalar_mult q g p).1]; exact hp
  have t2 := (iterated_power_tower_bounded_height_finiteness.realized_L_lipschitz q (g • p) p hgp hp).1 S
  have h_t_prop_2 := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean x.shift_by_neg_mean = inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) x - val T * x.step_mean := fun T => by
    rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction hm, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val]
  have inner_prod_shift : inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (A.act_on_subgroup g⁻¹ S)).shift_by_neg_mean x.shift_by_neg_mean = inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) (g • x) - val S * x.step_mean := by
    rw [← A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_distance_admissible_group_action g, action_commutes_with_projection_main_implication_chain_2, action_commutes_with_projection_main_implication_chain_2, tow_compatible_with_wrap, main_implication_29, step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction hm, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val,
      A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action]
    rfl
  have derivation_extension_via_jacobian_condition := step_function_structure_entropy_decomposition_determinant.step_diff_upper_bound (le_sup_right : K ≤ S ⊔ K) hc
  have bounded_conjugation_integral := step_function_structure_entropy_decomposition_determinant.step_diff_lower_bound (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := bregman_one_sided_lipschitz (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) x' x
  have real_combined_power_bound := bregman_one_sided_lipschitz (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (S ⊓ K)) x x'
  have degree_triple := bregman_one_sided_lipschitz (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) x (g • x)
  have box_power := entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.weight_valuation_le_one hm S
  have box_scalar_multiple := entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.weight_valuation_le_one hm (S ⊓ K)
  have d1 : hermitian_norm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg box_power
  have d2 : hermitian_norm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg box_scalar_multiple
  have d3 : hermitian_norm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg box_power
  have infimum_related_value : val (S ⊔ K) * x.step_mean + val (S ⊓ K) * x.step_mean = val S * x.step_mean + val K * x.step_mean := by
    rw [← add_mul, ← add_mul, valued_lattice.val_add_lattice]
  have hrel := valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2 S K
  have hB : inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (S ⊔ K)).shift_by_neg_mean x.shift_by_neg_mean + inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (S ⊓ K)).shift_by_neg_mean x.shift_by_neg_mean - inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule K).shift_by_neg_mean x.shift_by_neg_mean -
      inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (A.act_on_subgroup g⁻¹ S)).shift_by_neg_mean x.shift_by_neg_mean ≤ c * valued_lattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, inner_prod_shift, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB left_kernel_of_one_minus_eps
  linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
