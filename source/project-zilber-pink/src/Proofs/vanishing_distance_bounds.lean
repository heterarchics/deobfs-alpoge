import Proofs.local_height_descent_bounds
import Proofs.degree_bound_conclusions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

namespace distance_bound_with_functions
variable {A : masking_structure}

private theorem rank_drop_bound {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.e7_structure} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.lift_zmod_equidistribution_approximation π).M k} (h : E.matrix_family_local_compat π E')
    (s q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (e : ℕ) :
    valued_lattice.rel ((E'.atom_collection e).map (row_vector_from_pair (π.lift_zmod_equidistribution_approximation s, π.lift_zmod_equidistribution_approximation q) e) : (A.lift_zmod_equidistribution_approximation π).M.Sub Unit)
      (A.truncated_composition_in_kernel π ((E.atom_collection e).map (row_vector_from_pair ((s : A.F), (q : A.F)) e))) ≤ finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e) := by
  have low := A.B.tate_data_axiom π (row_vector_from_pair (s, q) e) (E.atom_collection e)
  rw [matrix_step_filtration_foundations.pair_operation_commutes_with_ring_map, quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_step_filtration_foundations.pair_operation_commutes_with_ring_map] at low
  refine (valued_lattice.rel_antitone_right_submodule_relation_properties _ low).trans ?_
  rw [← finite_strict_complete_distance.rel_toReal_eq_rel, ← A.B.preserves_lattice_configuration_box_element π (E.atom_collection e),
    ← finite_strict_complete_distance.rel_toReal_eq_rank_diff (degree_bound_main_assembly.reduction_measure_inequalities.reduction_degree_bound E h e)]
  exact ENNReal.toReal_mono (finite_strict_complete_distance.rel_C_L_finite _ _) (distance_structure_entropy_decomposition_determinant.rel_monotone_map_le _ _ _ _)


private theorem evaluation_lifts_to_integral_points {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.e7_structure} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.lift_zmod_equidistribution_approximation π).M k} (h : E.matrix_family_local_compat π E')
    {s q : A.main_hypotheses_bundle_automorphic_transfer_framework_2} (hs : E'.bounded_prime_predicate (π.lift_zmod_equidistribution_approximation s, π.lift_zmod_equidistribution_approximation q)) : E.bounded_prime_predicate ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.parameterized_level_map v 0 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * s + (E.parameterized_level_map v 0 1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, E.cast v, matrix_map_int_to_ring] using h₀
  simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, h.1 v, matrix_map_int_to_ring] using congrArg π.lift_zmod_equidistribution_approximation int

private theorem main_reduction_result {k : ℕ} (E : A.B.bounded_matrix_family k) (π : A.e7_structure) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.lift_zmod_equidistribution_approximation π).M k) (s q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)
    (h : E.matrix_family_local_compat π E') (hs' : E'.bounded_prime_predicate (π.lift_zmod_equidistribution_approximation s, π.lift_zmod_equidistribution_approximation q)) :
    dist (A.field_map π (E.box_sum_over_finite_set ((s : A.F), (q : A.F)))) (E'.box_sum_over_finite_set (π.lift_zmod_equidistribution_approximation s, π.lift_zmod_equidistribution_approximation q)) ^ 2 ≤
      4 * E.is_real_vector * ∑ j ∈ Finset.range (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (E'.atom_collection (j + 1)) - finite_strict_complete_distance.theta_log_map (E.atom_collection (j + 1))) := by
  have hp := evaluation_lifts_to_integral_points E h hs'
  have h_matrix_eq : E'.is_real_vector = E.is_real_vector := by rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, h.2.2, matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector]
  have hx : step_function_is_staircase (E'.box_sum_over_finite_set (π.lift_zmod_equidistribution_approximation s, π.lift_zmod_equidistribution_approximation q)) 1 E.is_real_vector :=
    bounded_at_one_iff.2 (h_matrix_eq ▸ E'.step_id_on_valid hs' ▸ E'.bound_at_infinity hs'.1)
  have hy : step_function_is_staircase (A.field_map π (E.box_sum_over_finite_set ((s : A.F), (q : A.F)))) 1 E.is_real_vector :=
    bounded_at_one_iff.2 (masking_structure.preserved_under_submodule_elimination_and_entropy_4 π (E.step_id_on_valid hp ▸ E.bound_at_infinity hp.1))
  have mean : (E'.box_sum_over_finite_set (π.lift_zmod_equidistribution_approximation s, π.lift_zmod_equidistribution_approximation q)).step_mean = (A.field_map π (E.box_sum_over_finite_set ((s : A.F), (q : A.F)))).step_mean := by
    rw [masking_structure.map_preserves_lattice_configuration_box_element_3, ← E.step_id_on_valid hp, ← E'.step_id_on_valid hs', E.equals_sum hp.1, E'.equals_sum hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact masking_structure.map_preserves_lattice_configuration_box_element_3 π (E.z v)
  have l1 : ∫ a, valued_lattice.rel ((E'.box_sum_over_finite_set (π.lift_zmod_equidistribution_approximation s, π.lift_zmod_equidistribution_approximation q)).step a)
      ((A.field_map π (E.box_sum_over_finite_set ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (E'.atom_collection (j + 1)) - finite_strict_complete_distance.theta_log_map (E.atom_collection (j + 1))) := by
    rw [integral_of_step_function_via_riemann_sum one_pos (r := E.is_real_vector) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => valued_lattice.rel_zero_of_le (by rw [hy.scaled_component_has.low a (mul_one (E.is_real_vector : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => valued_lattice.rel_zero_of_le (by rw [hx.2.2 a (mul_one (E.is_real_vector : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [matrix_submodule_construction.sum_Ioc_reindex_matrix_submodule_construction_3 _ fun a => valued_lattice.rel ((E'.box_sum_over_finite_set (π.lift_zmod_equidistribution_approximation s, π.lift_zmod_equidistribution_approximation q)).step a)
      ((A.field_map π (E.box_sum_over_finite_set ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [masking_structure.red_step_commutes, matrix_submodule_construction.step_as_level_map E.tomatrix_step_function_data_structure hp, ← h_matrix_eq, matrix_submodule_construction.step_as_level_map E' hs']
    exact rank_drop_bound E h s q _
  have law := (step_function_structure_entropy_decomposition_determinant.distance_bound_by_relative_integral hx.scaled_component_has hy.scaled_component_has).1
  rw [step_function_structure_entropy_decomposition_determinant.integral_abs_difference_equals_twice_relative_integral mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.is_real_vector.cast_nonneg (α := ℝ))]

private theorem smul_eq_filtration_winding_number_lattice {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.bounded_prime_predicate p) : D.bounded_prime_predicate (c • p) ∧ D.box_sum_over_finite_set (c • p) = D.box_sum_over_finite_set p := by
  have off : D.bounded_prime_predicate (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.step_id_on_valid off, ← D.step_id_on_valid hp]
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (D.make_bound_element (D.property_R_monotone_with_params a)).smul_eq_filtration_winding_number_lattice p hc)

end distance_bound_with_functions
open distance_bound_with_functions

theorem main_main_estimates_and_descent : distance_bound_with_functions := by
  intro A k R H N z C
  have rr : (C.E.is_real_vector : ℝ) = k * R := by exact_mod_cast local_height_difference.rank_equals_kR C
  refine ⟨local_height_difference.defect_at_b C.E, local_height_difference.global_height_sum_at_prime C.E,
    ⟨local_height_difference.local_height_nonneg_local_height_difference degree_bound_main_assembly.main_valuation_sum_bound_result C.E, local_height_difference.height_sum_bounded_by_dim degree_bound_main_assembly.main_valuation_sum_bound_result C.E⟩,
    ⟨local_height_difference.global_height_sum_nonneg C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (local_height_difference.log_weighted_height_bound degree_bound_main_assembly.degree_lower_bound_with_prime_correction_conclusion C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.scaled_ker_projection
    simp only [hz, C.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3, rr, error_term_bound_sieve_bilinear_intersection_axioms]
    have proj_second_component : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := degree_bound_main_assembly.reduction_mod_prime_property_holds A C P hP
  have hE := hex.choose_spec
  have lift_zmod_eq : P.lift_zmod_equidistribution_approximation (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) = (Q : algebraic_closure_zmod P.1) := by simp [Pair.lift_zmod_equidistribution_approximation]
  have hc : (Q : algebraic_closure_zmod P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have h_lift_eq : P.lift_zmod_equidistribution_approximation s = (Q : algebraic_closure_zmod P.1) * σ.coeff 0 := by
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
      ← map_natCast (algebraMap (ZMod P.1) (algebraic_closure_zmod P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz, map_one]
  set s' : A.main_hypotheses_bundle_automorphic_transfer_framework_2 := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * s with h_s_def_4
  have lift_coeff_zero : P.lift_zmod_equidistribution_approximation s' = σ.coeff 0 := by
    rw [h_s_def_4, map_mul, map_natCast, h_lift_eq, Nat.cast_pow, ← mul_assoc, h_q_pow_eq_one, one_mul]
  have h_twisted_steps_2 : hex.choose.bounded_prime_predicate (P.lift_zmod_equidistribution_approximation s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, hE.1 v, C.parameterized_level_map v, shear_update_and_product_bounds.negated_fin_embedding, lift_coeff_zero, sub_eq_add_neg] using hu
  have existence_special_eigenvector : (P.lift_zmod_equidistribution_approximation s, P.lift_zmod_equidistribution_approximation (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) = (Q : algebraic_closure_zmod P.1) • (P.lift_zmod_equidistribution_approximation s', (1 : algebraic_closure_zmod P.1)) := by
    rw [lift_coeff_zero, h_lift_eq, lift_zmod_eq]
    simp [Prod.smul_mk]
  obtain ⟨h_scalar_commutes, implication⟩ := smul_eq_filtration_winding_number_lattice hex.choose (P.lift_zmod_equidistribution_approximation s', 1) hc h_twisted_steps_2
  rw [← existence_special_eigenvector] at h_scalar_commutes implication
  have d := main_reduction_result C.E P hex.choose s (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) hE h_scalar_commutes
  have hres : constant_term_to_one_point σ = constant_term_to_one_point (P.2 s') := by
    simp only [constant_term_to_one_point]
    rw [← lift_coeff_zero]
    rfl
  have eval_mod_p_with_shift := degree_bound_main_assembly.pairing_structure_instance A C P hex.choose s' hE inj h_twisted_steps_2
  rw [hres, eval_mod_p_with_shift, ← implication, local_height_difference.local_height_difference_unfold C.E hex, ← rr]
  simpa [of_mem_x] using d

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
