import Proofs.sieve_nonzero_edge_count

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace sieve_nonzero_property
variable {A : masking_structure} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem sqrt_2 (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.computable_with_exp_bound} (hs : ∀ v, s ≠ N v) : C.E.exists_nonvanishing_homogeneous ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.linear_map_preserves_reduction v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_map_preserves_reduction, C.E.cast v, C.degree_shifted_map v, matrix_map_int_to_ring, shear_update_and_product_bounds.pair_index_to_nat, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem fin (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.computable_with_exp_bound} (hs : ∀ v, s ≠ N v) : A.finite_step_range_condition (C.ef s) := by
  have hp := sqrt_2 C hs
  rw [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef, ← C.E.step_identity_on_valid_points hp]
  refine ⟨(C.E.range_of_bound_elements_finite.image (·.ef ((s : A.F), 1))).subset
    (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects, C.E.bound_element_eval_nonzero_point _ hp.1]
  exact matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ (C.E.unit_set_membership_of_bounds (fun v => (C.E.fin v).2) _ _).1

theorem scaling_preserves_degree (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.computable_with_exp_bound} (hs : ∀ v, s ≠ N v) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (C.ef s) (k * R) := by
  have hp := sqrt_2 C hs
  have hR : C.E.is_real_vector = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, C.range]
  rw [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef, ← C.E.step_identity_on_valid_points hp, ← hR]
  exact C.E.ratio_bound_at_origin hp.1

end sieve_nonzero_property

theorem sieve_nonzero_property_result : sieve_nonzero_property := fun _ _ _ _ _ _ C _ hs => ⟨sieve_nonzero_property.fin C hs, sieve_nonzero_property.scaling_preserves_degree C hs⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
