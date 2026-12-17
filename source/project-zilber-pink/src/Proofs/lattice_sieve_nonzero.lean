import Proofs.sieve_nonzero_edge_count

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace sieve_nonzero_property
variable {A : masking_structure} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem identity_lift_in_equivalence_class (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2} (hs : ∀ v, s ≠ N v) : C.E.bounded_prime_predicate ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.linear_combination_of_evaluations v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, C.E.cast v, C.parameterized_level_map v, matrix_map_int_to_ring, shear_update_and_product_bounds.negated_fin_embedding, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem fin (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2} (hs : ∀ v, s ≠ N v) : A.finite_step_range_condition (C.box_sum_over_finite_set s) := by
  have hp := identity_lift_in_equivalence_class C hs
  rw [masking_structure.step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, ← C.E.step_id_on_valid hp]
  refine ⟨(C.E.divided_power_range_finite.image (·.box_sum_over_finite_set ((s : A.F), 1))).subset
    (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_of_eval_map_decomposition, C.E.div_pow_map_eq_map _ hp.1]
  exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (C.E.unit_step_membership (fun v => (C.E.fin v).2) _ _).1

theorem eval_point_bounded_by_kR (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2} (hs : ∀ v, s ≠ N v) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (C.box_sum_over_finite_set s) (k * R) := by
  have hp := identity_lift_in_equivalence_class C hs
  have hR : C.E.is_real_vector = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, C.range]
  rw [masking_structure.step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, ← C.E.step_id_on_valid hp, ← hR]
  exact C.E.bound_at_infinity hp.1

end sieve_nonzero_property

theorem sieve_nonzero_property_result : sieve_nonzero_property := fun _ _ _ _ _ _ C _ hs => ⟨sieve_nonzero_property.fin C hs, sieve_nonzero_property.eval_point_bounded_by_kR C hs⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
