import Proofs.local_height_descent_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data

namespace configuration_step_properties
variable {A : masking_structure} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem constraint_edge_eval (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (v : Fin k) (a b : A.F) : C.E.linear_map_preserves_reduction v (a, b) = a - (N v : A.F) * b := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_map_preserves_reduction, C.E.cast v, C.degree_shifted_map v, matrix_map_int_to_ring, shear_update_and_product_bounds.pair_index_to_nat]
  ring

theorem sqrt_2 (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.computable_with_exp_bound} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.exists_nonvanishing_homogeneous ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [constraint_edge_eval, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem constraint_edge_negation (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {a b : A.F} (hp : C.E.exists_nonvanishing_homogeneous (a, b)) : C.E.exists_nonvanishing_homogeneous (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [constraint_edge_eval] at h ⊢
    linear_combination -h

theorem weight_equals_k_times_rho (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) : C.E.is_real_vector = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, C.range]

theorem nat_cast_add (s : A.computable_with_exp_bound) (Q e : ℕ) :
    quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) e) = matrix_step_filtration_foundations.pair_to_monomial_matrix ((s : A.F), (Q : A.F)) e := by
  rw [quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_step_filtration_foundations.pair_fn_commutes_with_map]
  simp

theorem nat_cast_neg_add (s : A.computable_with_exp_bound) (Q e : ℕ) :
    quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.computable_with_exp_bound) (-s) e) = matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.F) (-(s : A.F)) e := by
  rw [quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_step_filtration_foundations.binary_fn_commutes_with_map]
  simp

theorem fin (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {p : A.F × A.F} (hp : C.E.exists_nonvanishing_homogeneous p) : A.finite_step_range_condition (C.E.ef p) := by
  rw [← C.E.step_identity_on_valid_points hp]
  refine ⟨(C.E.range_of_bound_elements_finite.image (·.ef p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects, C.E.bound_element_eval_nonzero_point _ hp.1]
  exact matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ (C.E.unit_set_membership_of_bounds (fun v => (C.E.fin v).2) _ _).1

theorem scaling_preserves_degree (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {p : A.F × A.F} (hp : C.E.exists_nonvanishing_homogeneous p) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (C.E.ef p) (k * R) := by
  rw [← C.E.step_identity_on_valid_points hp, ← weight_equals_k_times_rho C]
  exact C.E.ratio_bound_at_origin hp.1

theorem step_mean (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {p : A.F × A.F} (hp : C.E.exists_nonvanishing_homogeneous p) : (C.E.ef p).step_mean = ∑ v, (z v).step_mean := by
  rw [← C.E.step_identity_on_valid_points hp, C.E.euclidean_sequence_length_sum hp.1]
  simp [C.approximation_step_frobenius_approximation_convergence]

theorem submodule_eq_span_monomial_top (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.computable_with_exp_bound} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    C.E.atom_collection (j + 1) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.atom_collection j).map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.computable_with_exp_bound) (-s) j)) := by
  have hp := sqrt_2 C hs hQ
  rw [nat_cast_add, nat_cast_neg_add, matrix_step_filtration_foundations.pair_kernel_is_line hp.1, ← C.E.succ_valuation_identity (constraint_edge_negation C hp) j, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_comap,
    inf_comm]

theorem valuation_antisymmetric (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.computable_with_exp_bound} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    (C.E.atom_collection (j + 1)).map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1))) =
      (scaled_approximation C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := sqrt_2 C hs hQ
  have idx : C.E.top_index ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.top_index, weight_equals_k_times_rho, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [scaled_approximation, C.E.step_map_divisor_eval hp, nat_cast_add]
  exact congrArg (fun e => (C.E.atom_collection e).map (matrix_step_filtration_foundations.pair_to_monomial_matrix ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem double_sum_range_reindex (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem filtration_sum_identity (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {p : A.F × A.F} (hp : C.E.exists_nonvanishing_homogeneous p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (finite_strict_complete_distance.r_log_bound (C.E.atom_collection j) - j * finite_strict_complete_distance.r_log_bound ((C.E.ef p).step ((k * R : ℕ) - (j : ℝ)))) =
      hermitian_norm (C.E.ef p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.degree_as_sum_of_steps_step_submodule_rank_defects hp.1, C.E.step_identity_on_valid_points hp, weight_equals_k_times_rho C]
  rw [(scaling_preserves_degree C hp).rep_norm_squared, A.top_val, mul_one, Finset.sum_sub_distrib, double_sum_range_reindex, ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end configuration_step_properties

theorem main_theorem_assembly_main_estimates_and_descent : configuration_step_properties := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := configuration_step_properties.sqrt_2 C hs hQ
  ⟨configuration_step_properties.fin C hp, configuration_step_properties.scaling_preserves_degree C hp, configuration_step_properties.step_mean C hp,
    fun j => ⟨configuration_step_properties.submodule_eq_span_monomial_top C hs hQ j, configuration_step_properties.valuation_antisymmetric C hs hQ j⟩, configuration_step_properties.filtration_sum_identity C hp⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
