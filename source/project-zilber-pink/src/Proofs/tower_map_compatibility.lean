import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.step_filtration_bounds
import Proofs.step_function_norm_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open bounded_height_framework.E.sieve_parameter_context (indicator_nonneg_real primrec_fst_of_tuple)
open bounded_height_framework.E (integer_valued_function bounded_prime_predicate transformed_process)
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

private theorem tow_compatible_with_wrap {A : masking_structure} (g : exists_renaming_subgroup) (T : A.M.Sub Unit) :
    A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g (step_function_structure_entropy_decomposition_determinant.lift_equiv T) = step_function_structure_entropy_decomposition_determinant.lift_equiv (A.act_on_subgroup g T) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [A.toadmissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action]
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_value]
  split_ifs <;> simp [masking_structure.act_on_subgroup]

private theorem action_commutes_with_projection_main_implication_chain_2 {A : masking_structure} (g : exists_renaming_subgroup) (y : A.M.F) :
    A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y.is_rat_of = (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y).is_rat_of := by
  show A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g (y.translate_step (-y.step_mean)) =
    (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y).translate_step (-(A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y).step_mean)
  rw [A.toadmissible_structure_entropy_decomposition_determinant.commutes_with_group_action, A.toadmissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2]

private theorem group_action_preimage_image_eq_self {A : masking_structure} (g : exists_renaming_subgroup) (S : A.M.Sub Unit) : A.act_on_subgroup g (A.act_on_subgroup g⁻¹ S) = S := by
  simp only [masking_structure.act_on_subgroup]
  rw [← A.multiplicative_action_instance.mul g g⁻¹ Unit S, mul_inv_cancel, A.multiplicative_action_instance.one]

theorem main_result_59 : prop_alias_subvariety_intersection_bound := by
  intro A C J c S_maps_basis_into_U eL eg q Λ p g x x' S K iterated_power_tower_bounded_height_finiteness hS hK hp left_kernel_of_one_minus_eps hc hx' hU hL hg
  have hm : entropy_decomposition_determinant.lift_sum_formula (A.M.Sub Unit) = 1 := A.lift_sum_formula
  have main_implication_13 : A.act_on_subgroup g (A.act_on_subgroup g⁻¹ S) = S := group_action_preimage_image_eq_self g S
  have submodule_closure_2 : A.sub_module_closure_inductive (A.act_on_subgroup g⁻¹ S) := hS.multiplicative_action_instance g⁻¹
  have opaque_implication_3 := (iterated_power_tower_bounded_height_finiteness.classified_sets_in q p S K hS hK).2
  have h_apply_sup := hU (S ⊔ K) (Or.inl rfl)
  have h_u_apply := hU (S ⊓ K) (Or.inr rfl)
  have def_index_map := hL K
  have h_witt_vector_5 := hL (A.act_on_subgroup g⁻¹ S)
  have h_inv_submodule_2 := (iterated_power_tower_bounded_height_finiteness.inv q g p).1 _ submodule_closure_2
  have h_inv_submodule := (iterated_power_tower_bounded_height_finiteness.inv q g Λ).1 _ submodule_closure_2
  rw [main_implication_13] at h_inv_submodule_2 h_inv_submodule
  have hgp : (A.filter_add_step q).atom_2 (g • p) = 0 := by rw [(A.degree_scalar_mul_add_log q g p).1]; exact hp
  have t2 := (iterated_power_tower_bounded_height_finiteness.minimizer_stability q (g • p) p hgp hp).1 S
  have h_t_prop_2 := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of x.is_rat_of = fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T) x - val T * x.step_mean := fun T => by
    rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub hm, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val]
  have inner_prod_shift : fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (A.act_on_subgroup g⁻¹ S)).is_rat_of x.is_rat_of = fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) (g • x) - val S * x.step_mean := by
    rw [← A.toadmissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_3 g, action_commutes_with_projection_main_implication_chain_2, action_commutes_with_projection_main_implication_chain_2, tow_compatible_with_wrap, main_implication_13, step_function_structure_entropy_decomposition_determinant.proj_mul_sub hm, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val,
      A.toadmissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2]
    rfl
  have derivation_extension_via_jacobian_condition := step_function_structure_entropy_decomposition_determinant.step_inf_upper_bound (le_sup_right : K ≤ S ⊔ K) hc
  have bounded_conjugation_integral := step_function_structure_entropy_decomposition_determinant.step_inf_lower_bound (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := inner_lipschitz_in_second_arg (step_function_structure_entropy_decomposition_determinant.lift_equiv S) x' x
  have shift_two := inner_lipschitz_in_second_arg (step_function_structure_entropy_decomposition_determinant.lift_equiv (S ⊓ K)) x x'
  have degree_triple := inner_lipschitz_in_second_arg (step_function_structure_entropy_decomposition_determinant.lift_equiv S) x (g • x)
  have bound_iterated := entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.unit_norm_leq_one hm S
  have k_leq_R_bound := entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.unit_norm_leq_one hm (S ⊓ K)
  have d1 : p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg bound_iterated
  have d2 : p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg k_leq_R_bound
  have d3 : p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg bound_iterated
  have infimum_related_value : val (S ⊔ K) * x.step_mean + val (S ⊓ K) * x.step_mean = val S * x.step_mean + val K * x.step_mean := by
    rw [← add_mul, ← add_mul, valued_lattice.val_add_modular]
  have hrel := valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3 S K
  have hB : fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (S ⊔ K)).is_rat_of x.is_rat_of + fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (S ⊓ K)).is_rat_of x.is_rat_of - fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv K).is_rat_of x.is_rat_of -
      fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (A.act_on_subgroup g⁻¹ S)).is_rat_of x.is_rat_of ≤ c * valued_lattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, inner_prod_shift, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB left_kernel_of_one_minus_eps
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
