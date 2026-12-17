import Proofs.local_height_telescoping
import Proofs.degree_bound_approximation
import Proofs.matrix_ring_homomorphism
import Proofs.coeff_vector_poly_degree
import Proofs.sylvester_matrix_invertibility

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations
  bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

namespace distance_bound_via_functions
variable {A : masking_structure}

private theorem relation_bound_via_scalar_map {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.pair_type_of_A_F} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.project_x π).M k}
    (h : E.compatible_triple_prop π E')
    (s q : A.computable_with_exp_bound) (e : ℕ) :
    valued_lattice.rel ((E'.atom_collection e).map (pair_to_monomial_matrix (π.project_x s, π.project_x q) e) : (A.project_x π).M.Sub Unit)
      (A.subgroup_map π ((E.atom_collection e).map (pair_to_monomial_matrix ((s : A.F), (q : A.F)) e))) ≤
          finite_strict_complete_distance.log_cubed_bound (E'.atom_collection e) - finite_strict_complete_distance.log_cubed_bound (E.atom_collection e) := by
  have low := A.B.tate_data_axiom π (pair_to_monomial_matrix (s, q) e) (E.atom_collection e)
  rw [matrix_step_filtration_foundations.pair_fn_commutes_with_map, matrix_map_algebra_map_algebraic_number_theory_minkowski_3, matrix_step_filtration_foundations.pair_fn_commutes_with_map] at low
  refine (valued_lattice.rel_antimono_right _ low).trans ?_
  rw [← finite_strict_complete_distance.rel_toReal, ← A.B.sub_module_map_compat π (E.atom_collection e),
    ← finite_strict_complete_distance.rel_toReal_eq_rank_sub (degree_bound_main_assembly.reduction_measure_inequalities.reduction_mass_monotone E h e)]
  exact ENNReal.toReal_mono (finite_strict_complete_distance.rank_relation_finite _ _) (distance_structure_entropy_decomposition_determinant.rel_le_of_monotone_val_preserving _ _ _ _)

private theorem splitting_field_root_transfer {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.pair_type_of_A_F} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.project_x π).M k}
    (h : E.compatible_triple_prop π E')
    {s q : A.computable_with_exp_bound} (hs : E'.twisted_all_steps_in_complement (π.project_x s, π.project_x q)) : E.twisted_all_steps_in_complement ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.degree_shifted_map v 0 0 : A.computable_with_exp_bound) * s + (E.degree_shifted_map v 0 1 : A.computable_with_exp_bound) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, E.cast v, matrix_map_int_to_ring] using h₀
  simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, h.1 v, matrix_map_int_to_ring] using congrArg π.project_x int

private theorem embedding_properties_assembly {k : ℕ} (E : A.B.bounded_matrix_family k) (π : A.pair_type_of_A_F) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.project_x π).M k)
    (s q : A.computable_with_exp_bound)
    (h : E.compatible_triple_prop π E') (hs' : E'.twisted_all_steps_in_complement (π.project_x s, π.project_x q)) :
    dist (A.fiber_map_x π (E.ef ((s : A.F), (q : A.F)))) (E'.ef (π.project_x s, π.project_x q)) ^ 2 ≤
      4 * E.total_rank_sum * ∑ j ∈ Finset.range (2 * E.total_rank_sum),
          (finite_strict_complete_distance.log_cubed_bound (E'.atom_collection (j + 1)) - finite_strict_complete_distance.log_cubed_bound (E.atom_collection (j + 1))) := by
  have hp := splitting_field_root_transfer E h hs'
  have h_matrix_eq : E'.total_rank_sum = E.total_rank_sum := by rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, h.2.2, matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum]
  have hx : step_function_is_staircase (E'.ef (π.project_x s, π.project_x q)) 1 E.total_rank_sum :=
    bounded_iff.2 (h_matrix_eq ▸ E'.step_identity_on_valid_points hs' ▸ E'.ratio_bound_at_origin hs'.1)
  have hy : step_function_is_staircase (A.fiber_map_x π (E.ef ((s : A.F), (q : A.F)))) 1 E.total_rank_sum :=
    bounded_iff.2 (masking_structure.bounded_support_preserved_by_integral π (E.step_identity_on_valid_points hp ▸ E.ratio_bound_at_origin hp.1))
  have mean : (E'.ef (π.project_x s, π.project_x q)).step_mean =
      (A.fiber_map_x π (E.ef ((s : A.F), (q : A.F)))).step_mean := by
    rw [masking_structure.map_preserves_lattice_configuration_box_element_3, ← E.step_identity_on_valid_points hp, ← E'.step_identity_on_valid_points hs', E.euclidean_sequence_length_sum hp.1, E'.euclidean_sequence_length_sum hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact masking_structure.map_preserves_lattice_configuration_box_element_3 π (E.z v)
  have l1 : ∫ a, valued_lattice.rel ((E'.ef (π.project_x s, π.project_x q)).step a)
      ((A.fiber_map_x π (E.ef ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.total_rank_sum), (finite_strict_complete_distance.log_cubed_bound (E'.atom_collection (j + 1)) - finite_strict_complete_distance.log_cubed_bound (E.atom_collection (j + 1))) := by
    rw [integral_step_function_as_sum_entropy_decomposition_determinant one_pos (r := E.total_rank_sum) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hy.exists_bounded.low a (mul_one (E.total_rank_sum : ℝ) ▸ ha)]; exact
                                                                                  le_top))
      (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hx.2.2 a (mul_one (E.total_rank_sum : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [matrix_submodule_construction.sum_Ioc_eq_sum_fin _ fun a => valued_lattice.rel ((E'.ef (π.project_x s, π.project_x q)).step a)
      ((A.fiber_map_x π (E.ef ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [masking_structure.proj_step_commutes, matrix_submodule_construction.derivation_step_map_identity E.tomatrix_step_function_data_structure hp, ← h_matrix_eq,
        matrix_submodule_construction.derivation_step_map_identity E' hs']
    exact relation_bound_via_scalar_map E h s q _
  have law := (step_function_structure_entropy_decomposition_determinant.dist_squared_bound_by_copair_integral hx.exists_bounded hy.exists_bounded).1
  rw [step_function_structure_entropy_decomposition_determinant.integral_abs_diff_copair mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.total_rank_sum.cast_nonneg (α := ℝ))]

private theorem scalar_multiplication_commutes_with_evaluation {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}
    (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.twisted_all_steps_in_complement p) : D.twisted_all_steps_in_complement (c • p) ∧ D.ef (c • p) = D.ef p := by
  have off : D.twisted_all_steps_in_complement (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.step_identity_on_valid_points off, ← D.step_identity_on_valid_points hp]
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (D.make_bound_element (D.top_index a)).scalar_multiplication_commutes_with_evaluation p hc)

end distance_bound_via_functions
open distance_bound_via_functions

theorem main_result_module_2 : distance_bound_via_functions := by
  intro A k R H N z C
  have rr : (C.E.total_rank_sum : ℝ) = k * R := by exact_mod_cast local_height_difference.rank_equals_kR C
  refine ⟨local_height_difference.defect_at_b C.E, local_height_difference.global_height_sum_at_prime C.E,
    ⟨local_height_difference.local_height_nonneg_local_height_difference degree_bound_main_assembly.main_valuation_sum_bound_result C.E,
        local_height_difference.height_sum_bounded_by_dim degree_bound_main_assembly.main_valuation_sum_bound_result C.E⟩,
    ⟨local_height_difference.global_height_sum_nonneg C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (local_height_difference.log_weighted_height_bound degree_bound_main_assembly.degree_lower_bound_with_prime_correction_conclusion C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.approximation_step_frobenius_approximation_convergence
    simp only [hz, C.H_eq_via_subtype, rr, error_term_bound_sieve_bilinear_intersection_axioms]
    have add_params : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤
        2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := degree_bound_main_assembly.prime_nondivisibility_corollary A C P hP
  have hE := hex.choose_spec
  have lift_zmod_eq : P.project_x (Q : A.computable_with_exp_bound) = (Q : algebraic_closure_zmod P.1) := by simp [Pair.project_x]
  have hc : (Q : algebraic_closure_zmod P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have h_lift_eq_2 : P.project_x s = (Q : algebraic_closure_zmod P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have h_q_pow_eq_one : (Q : algebraic_closure_zmod P.1) ^ ((P.1 : ℕ) - 2) * (Q : algebraic_closure_zmod P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (algebraic_closure_zmod P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (algebraic_closure_zmod P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz,
          map_one]
  set s' : A.computable_with_exp_bound := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.computable_with_exp_bound) * s with h_s_def_3
  have lift_coeff_zero : P.project_x s' = σ.coeff 0 := by
    rw [h_s_def_3, map_mul, map_natCast, h_lift_eq_2, Nat.cast_pow, ← mul_assoc, h_q_pow_eq_one, one_mul]
  have h_twisted_steps_2 : hex.choose.twisted_all_steps_in_complement (P.project_x s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, hE.1 v, C.degree_shifted_map v, shear_update_and_product_bounds.pair_index_to_nat, lift_coeff_zero, sub_eq_add_neg] using hu
  have existence_special_eigenvector : (P.project_x s, P.project_x (Q : A.computable_with_exp_bound)) = (Q : algebraic_closure_zmod P.1) • (P.project_x s', (1 : algebraic_closure_zmod P.1)) := by
    rw [lift_coeff_zero, h_lift_eq_2, lift_zmod_eq]
    simp [Prod.smul_mk]
  obtain ⟨h_scalar_commutes, implication⟩ := scalar_multiplication_commutes_with_evaluation hex.choose (P.project_x s', 1) hc h_twisted_steps_2
  rw [← existence_special_eigenvector] at h_scalar_commutes implication
  have d := embedding_properties_assembly C.E P hex.choose s (Q : A.computable_with_exp_bound) hE h_scalar_commutes
  have hres : constant_term_to_one_point σ = constant_term_to_one_point (P.2 s') := by
    simp only [constant_term_to_one_point]
    rw [← lift_coeff_zero]
    rfl
  have optimality_variance_bound := degree_bound_main_assembly.pair_map_corollary A C P hex.choose s' hE inj h_twisted_steps_2
  rw [hres, optimality_variance_bound, ← implication, local_height_difference.local_height_difference_unfold C.E hex, ← rr]
  simpa [scaled_approximation] using d

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

namespace step_sequence_properties
variable {A : masking_structure} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem evaluation_formula_constraint_edge_filtration_evaluation (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (v : Fin k) (a b : A.F) : C.E.linear_2 v (a, b) =
    a - (N v : A.F) * b := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, C.E.cast v, C.degree_shifted_map v, matrix_map_int_to_ring, shear_update_and_product_bounds.pair_index_to_nat]
  ring

theorem sqrt_2 (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.computable_with_exp_bound} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.twisted_all_steps_in_complement ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [evaluation_formula_constraint_edge_filtration_evaluation, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem constraint_edge_negation (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {a b : A.F} (hp : C.E.twisted_all_steps_in_complement (a, b)) : C.E.twisted_all_steps_in_complement (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [evaluation_formula_constraint_edge_filtration_evaluation] at h ⊢
    linear_combination -h

theorem weight_equals_k_times_rho (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) : C.E.total_rank_sum = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, C.range]

theorem nat_cast_add (s : A.computable_with_exp_bound) (Q e : ℕ) :
    matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) e) = matrix_step_filtration_foundations.pair_to_monomial_matrix ((s : A.F), (Q : A.F)) e := by
  rw [matrix_map_algebra_map_algebraic_number_theory_minkowski_3, matrix_step_filtration_foundations.pair_fn_commutes_with_map]
  simp

theorem nat_cast_neg_add (s : A.computable_with_exp_bound) (Q e : ℕ) :
    matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.computable_with_exp_bound) (-s) e) = matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.F) (-(s : A.F)) e := by
  rw [matrix_map_algebra_map_algebraic_number_theory_minkowski_3, matrix_step_filtration_foundations.binary_fn_commutes_with_map]
  simp

theorem fin (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {p : A.F × A.F} (hp : C.E.twisted_all_steps_in_complement p) : A.finite_step_range_condition (C.E.ef p) := by
  rw [← C.E.step_identity_on_valid_points hp]
  refine ⟨(C.E.range_of_bound_elements_finite.image (·.ef p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects, C.E.bound_element_eval_nonzero_point _ hp.1]
  exact matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ (C.E.unit_set_membership_of_bounds (fun v => (C.E.fin v).2) _ _).1

theorem evaluation_divisibility (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {p : A.F × A.F} (hp : C.E.twisted_all_steps_in_complement p) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (C.E.ef p) (k * R) := by
  rw [← C.E.step_identity_on_valid_points hp, ← weight_equals_k_times_rho C]
  exact C.E.ratio_bound_at_origin hp.1

theorem step_mean (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {p : A.F × A.F} (hp : C.E.twisted_all_steps_in_complement p) : (C.E.ef p).step_mean = ∑ v,
    (z v).step_mean := by
  rw [← C.E.step_identity_on_valid_points hp, C.E.euclidean_sequence_length_sum hp.1]
  simp [C.approximation_step_frobenius_approximation_convergence]

theorem filtration_meet_step_relation (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.computable_with_exp_bound} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    C.E.atom_collection (j + 1) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.atom_collection j).map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.computable_with_exp_bound) (-s) j)) := by
  have hp := sqrt_2 C hs hQ
  rw [nat_cast_add, nat_cast_neg_add, matrix_step_filtration_foundations.pair_kernel_is_line hp.1, ← C.E.succ_valuation_identity (constraint_edge_negation C hp) j,
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_comap,
    inf_comm]

theorem valuation_antisymmetric (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.computable_with_exp_bound} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    (C.E.atom_collection (j + 1)).map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1))) =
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

theorem sum_filtration_step_identity (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {p : A.F × A.F} (hp : C.E.twisted_all_steps_in_complement p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (finite_strict_complete_distance.log_cubed_bound (C.E.atom_collection j) - j * finite_strict_complete_distance.log_cubed_bound
        ((C.E.ef p).step ((k * R : ℕ) - (j : ℝ)))) =
      norm_from_origin (C.E.ef p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.degree_as_sum_of_steps_step_submodule_rank_defects hp.1, C.E.step_identity_on_valid_points hp, weight_equals_k_times_rho C]
  rw [(evaluation_divisibility C hp).rep_norm_squared, A.top_val, mul_one, Finset.sum_sub_distrib, double_sum_range_reindex,
      ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end step_sequence_properties

theorem main_theorem_assembly_main_estimates_and_descent : step_sequence_properties := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := step_sequence_properties.sqrt_2 C hs hQ
  ⟨step_sequence_properties.fin C hp, step_sequence_properties.evaluation_divisibility C hp, step_sequence_properties.step_mean C hp,
    fun j => ⟨step_sequence_properties.filtration_meet_step_relation C hs hQ j, step_sequence_properties.valuation_antisymmetric C hs hQ j⟩, step_sequence_properties.sum_filtration_step_identity C hp⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open Polynomial Matrix

namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

open entropy_decomposition_determinant.matrix_step_filtration_foundations

private theorem matrix_product_step_recurrence {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R)
    (α β : R) (e : ℕ) :
    matrix_to_companion_matrix g (e + 1) * bidiagonal_matrix α β e =
      bidiagonal_matrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * matrix_to_companion_matrix g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) =
      C α * matrix_row_to_poly g 0 + C β * matrix_row_to_poly g 1 := by
    simp only [matrix_row_to_poly, map_add, map_mul]
    ring
  ext i j
  have hc : (poly_shift_matrix (C α * matrix_row_to_poly g 0 + C β * matrix_row_to_poly g 1) e (e + 1) * matrix_to_companion_matrix g e) i j =
      (poly_shift_matrix (C α * matrix_row_to_poly g 0 + C β * matrix_row_to_poly g 1) e (e + 1) *ᵥ
        charpoly_coeff_vector_truncation.dual_coefficient_eval e (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [binary_fn_equals_poly_fn (α * g 0 0 + β * g 1 0), hl, hc,
    charpoly_coeff_vector_truncation.matrix_vector_coeff_product _ (charpoly_coeff_vector_truncation.mixed_power_degree_bound g j), matrix_mul_companion_entry]
  simp only [matrix_to_companion_matrix, charpoly_coeff_vector_truncation.dual_coefficient_eval, Fin.val_succ, Fin.val_castSucc, h₁, h₂,
      ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem matrix_invertibility_property_holds : matrix_invertibility_property := by
  intro R _ s Q h_s_q_le_eta
  obtain ⟨u, v, huv⟩ := h_s_q_le_eta
  refine ⟨fun e => matrix_to_companion_matrix !![v, s; -u, Q] e, fun e => matrix_to_companion_matrix !![Q, -s; u, v] e, fun e =>
      ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← charpoly_mul_reversal, hg, charpoly_one_x]
  · rw [matrix_map_vec_mul]
    simp
  · rw [matrix_product_step_recurrence]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace local_height_integral_representation

theorem b_trivial_submodule_zero (A : masking_structure) (q : Nat.Primes) (n : A.X q) : A.B.prime_eval_at_point q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point, A.B.uniform_avg_eq, (A.prime_subgroup q).lattice_map_bot_is_bot, ring_like_structure_on_relation.limit_of_bottom_is_zero n.pt.2]

theorem b_top_submodule_zero_on_kernel (A : masking_structure) (q : Nat.Primes) {n : A.X q} (hn : (A.prime_subgroup q).atom_2 n = 0) :
    A.B.prime_eval_at_point q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := ring_like_structure_on_relation.limit_of_full_space (ι := Unit) n.pt.2
  rw [ring_like_structure_on_relation.sub_pow_unit_eq_id] at top
  rw [witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point, A.B.uniform_avg_eq, (A.prime_subgroup q).matrix_sub_top_eq_pow, top]
  exact mul_eq_zero_of_right _ hn

theorem bottom_subobject_eval_zero (A : masking_structure) (q : Nat.Primes) (n : A.X q) :
    local_height_function A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [local_height_function, b_trivial_submodule_zero A q n, mul_zero, add_zero]
  exact A.annihilator_bot_is_zero

theorem boundary_top_submodule_zero (A : masking_structure) (q : Nat.Primes) {n : A.X q} (hn : (A.prime_subgroup q).atom_2 n = 0) :
    local_height_function A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [local_height_function, b_top_submodule_zero_on_kernel A q hn, mul_zero, add_zero]
  exact A.degree_top_eq_zero_height_and_prime_bounds_2

theorem integral_representation_of_eval (A : masking_structure) (q : Nat.Primes) {n : A.X q} {y : A.M.F}
    (hn : (A.prime_subgroup q).atom_2 n = 0)
    (hy : A.finite_step_range_condition y) : A.dual_weighted_def q n y = -∫ a, local_height_function A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.prime_eval_at_point q (y.step a) n :=
    (step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_2 hy.1 (fun S => A.B.prime_eval_at_point q S n) (b_trivial_submodule_zero A q n)
        (b_top_submodule_zero_on_kernel A q hn)).const_mul _
  have h_linear_comb_integral : (A.prime_subgroup q).b y n = ∫ a, A.B.prime_eval_at_point q (y.step a) n := by
    simp only [(A.prime_subgroup q).bilinear_form_integral_representation y hy.1 n hn, witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point, A.B.uniform_avg_eq]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.degree_step_integrable_height_and_prime_bounds_2 hy
  simp only [masking_structure.dual_weighted_def, masking_structure.D, local_height_function, h_linear_comb_integral]
  rw [integral_add hd hb, integral_const_mul]
  simp only [masking_structure.degree_2]
  ring

theorem symmetric_sum_reindex (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end local_height_integral_representation

open local_height_integral_representation in
theorem instance_main_estimates_and_descent_2 : local_height_integral_representation := by
  intro A q n y R hn hy hR
  rw [integral_representation_of_eval A q hn hy,
    hR.integral_discretization (local_height_function A q n) (bottom_subobject_eval_zero A q n) (boundary_top_submodule_zero A q hn),
    symmetric_sum_reindex R fun a => local_height_function A q n (y.step a)]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
