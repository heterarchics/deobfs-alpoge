import Proofs.local_height_descent_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

namespace configuration_step_properties
variable {A : masking_structure} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem constraint_edge_eval (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (v : Fin k) (a b : A.F) : C.E.linear_combination_of_evaluations v (a, b) = a - (N v : A.F) * b := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, C.E.cast v, C.parameterized_level_map v, matrix_map_int_to_ring, shear_update_and_product_bounds.negated_fin_embedding]
  ring

theorem identity_lift_in_equivalence_class (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.bounded_prime_predicate ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [constraint_edge_eval, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem constraint_edge_negation (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {a b : A.F} (hp : C.E.bounded_prime_predicate (a, b)) : C.E.bounded_prime_predicate (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [constraint_edge_eval] at h ⊢
    linear_combination -h

theorem weight_equals_k_times_rho (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) : C.E.is_real_vector = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, C.range]

theorem nat_cast_add (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (Q e : ℕ) :
    quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) e) = matrix_step_filtration_foundations.row_vector_from_pair ((s : A.F), (Q : A.F)) e := by
  rw [quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_step_filtration_foundations.pair_operation_commutes_with_ring_map]
  simp

theorem nat_cast_neg_add (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (Q e : ℕ) :
    quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (-s) e) = matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.F) (-(s : A.F)) e := by
  rw [quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_step_filtration_foundations.linear_resultant_commutes_with_ring_map]
  simp

theorem fin (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {p : A.F × A.F} (hp : C.E.bounded_prime_predicate p) : A.finite_step_range_condition (C.E.box_sum_over_finite_set p) := by
  rw [← C.E.step_id_on_valid hp]
  refine ⟨(C.E.divided_power_range_finite.image (·.box_sum_over_finite_set p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_of_eval_map_decomposition, C.E.div_pow_map_eq_map _ hp.1]
  exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (C.E.unit_step_membership (fun v => (C.E.fin v).2) _ _).1

theorem eval_point_bounded_by_kR (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {p : A.F × A.F} (hp : C.E.bounded_prime_predicate p) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (C.E.box_sum_over_finite_set p) (k * R) := by
  rw [← C.E.step_id_on_valid hp, ← weight_equals_k_times_rho C]
  exact C.E.bound_at_infinity hp.1

theorem step_mean (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {p : A.F × A.F} (hp : C.E.bounded_prime_predicate p) : (C.E.box_sum_over_finite_set p).step_mean = ∑ v, (z v).step_mean := by
  rw [← C.E.step_id_on_valid hp, C.E.equals_sum hp.1]
  simp [C.scaled_ker_projection]

theorem target_equals_span_mu_top (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    C.E.atom_collection (j + 1) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.atom_collection j).map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (-s) j)) := by
  have hp := identity_lift_in_equivalence_class C hs hQ
  rw [nat_cast_add, nat_cast_neg_add, matrix_step_filtration_foundations.submodule_orthogonal_complement_eq_map hp.1, ← C.E.distance_increment_step_pair (constraint_edge_negation C hp) j, matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow,
    inf_comm]

theorem val_eq_under_mutual_morphism (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    (C.E.atom_collection (j + 1)).map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (j + 1))) =
      (of_mem_x C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := identity_lift_in_equivalence_class C hs hQ
  have idx : C.E.property_R_monotone_with_params ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.property_R_monotone_with_params, weight_equals_k_times_rho, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [of_mem_x, C.E.step_map_divisor_eval hp, nat_cast_add]
  exact congrArg (fun e => (C.E.atom_collection e).map (matrix_step_filtration_foundations.row_vector_from_pair ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem double_sum_weighted (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem filtration_sum_identity (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {p : A.F × A.F} (hp : C.E.bounded_prime_predicate p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (finite_strict_complete_distance.theta_log_map (C.E.atom_collection j) - j * finite_strict_complete_distance.theta_log_map ((C.E.box_sum_over_finite_set p).step ((k * R : ℕ) - (j : ℝ)))) =
      p_adic_norm_formula (C.E.box_sum_over_finite_set p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.bound_as_sum_of_steps hp.1, C.E.step_id_on_valid hp, weight_equals_k_times_rho C]
  rw [(eval_point_bounded_by_kR C hp).norm_sq_of_G_eq_j_times_v, A.lift_sum_formula, mul_one, Finset.sum_sub_distrib, double_sum_weighted, ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end configuration_step_properties

theorem main_theorem_assembly_main_estimates_and_descent : configuration_step_properties := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := configuration_step_properties.identity_lift_in_equivalence_class C hs hQ
  ⟨configuration_step_properties.fin C hp, configuration_step_properties.eval_point_bounded_by_kR C hp, configuration_step_properties.step_mean C hp,
    fun j => ⟨configuration_step_properties.target_equals_span_mu_top C hs hQ j, configuration_step_properties.val_eq_under_mutual_morphism C hs hQ j⟩, configuration_step_properties.filtration_sum_identity C hp⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
