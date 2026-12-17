import Proofs.reduction_valuation_bound

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace reduction_measure_inequalities
variable {A : masking_structure}

theorem red_commut_with_map (π : A.e7_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.main_hypotheses_bundle_automorphic_transfer_framework_2) (S : A.M.Sub κ) :
    A.B.red π (S.preimage_2 (quotient_alg_hom_cyclotomic_quotient_ring_construction t)) ≤ (A.B.red π S).preimage_2 (t.map π.lift_zmod_equidistribution_approximation) := by
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff]
  exact (A.B.tate_data_axiom π t _).trans ((A.B.red π).monotone (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_preimage_map_le _ _))

theorem red_lam_inequality (π : A.e7_structure) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (matrix_submodule_construction.lam z R) ≤ matrix_submodule_construction.lam (fun v => A.field_map π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := red_commut_with_map π (fun (_ : Unit) i => if i = j then (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) else 0) ((z j.1).step (R j.1 - j.2))
  have e₁ : quotient_alg_hom_cyclotomic_quotient_ring_construction (fun (_ : Unit) i => if i = j then (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) else 0) = fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [quotient_alg_hom_cyclotomic_quotient_ring_construction, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) else 0) π.lift_zmod_equidistribution_approximation =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem reduction_degree_bound {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.e7_structure} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.lift_zmod_equidistribution_approximation π).M k} (h : E.matrix_family_local_compat π E') (e : ℕ) :
    A.B.red π (E.atom_collection e) ≤ E'.atom_collection e := by
  rw [matrix_submodule_construction.decomposition_eval_eq_infimum E.tomatrix_step_function_data_structure E.cast E.one, matrix_submodule_construction.decomposition_eval_eq_infimum E' h.1 E.one, h.2.2, funext h.2.1]
  have h₁ := red_commut_with_map π (matrix_map_int_to_ring A.main_hypotheses_bundle_automorphic_transfer_framework_2 (matrix_submodule_construction.co E.parameterized_level_map E.R e)) (matrix_submodule_construction.lam E.z E.R)
  have e₁ : quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_map_int_to_ring A.main_hypotheses_bundle_automorphic_transfer_framework_2 (matrix_submodule_construction.co E.parameterized_level_map E.R e)) = matrix_map_int_to_ring A.F (matrix_submodule_construction.co E.parameterized_level_map E.R e) := by
    ext i j
    simp [quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_map_int_to_ring]
  have e₂ : (matrix_map_int_to_ring A.main_hypotheses_bundle_automorphic_transfer_framework_2 (matrix_submodule_construction.co E.parameterized_level_map E.R e)).map π.lift_zmod_equidistribution_approximation = matrix_map_int_to_ring _ (matrix_submodule_construction.co E.parameterized_level_map E.R e) := by
    ext i j
    simp [matrix_map_int_to_ring]
  rw [e₁, e₂] at h₁
  exact h₁.trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ (red_lam_inequality π E.z E.R))

theorem rank_drop_bound {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.e7_structure} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.lift_zmod_equidistribution_approximation π).M k} (h : E.matrix_family_local_compat π E') (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2)
    (e : ℕ) :
    valued_lattice.rel ((E'.atom_collection e).map (row_vector_from_pair (π.lift_zmod_equidistribution_approximation s, 1) e) : (A.lift_zmod_equidistribution_approximation π).M.Sub Unit)
      (A.truncated_composition_in_kernel π ((E.atom_collection e).map (row_vector_from_pair ((s : A.F), 1) e))) ≤ finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e) := by
  have low := A.B.tate_data_axiom π (row_vector_from_pair (s, 1) e) (E.atom_collection e)
  rw [matrix_step_filtration_foundations.pair_operation_commutes_with_ring_map, quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_step_filtration_foundations.pair_operation_commutes_with_ring_map, map_one, map_one] at low
  refine (valued_lattice.rel_antitone_right_submodule_relation_properties _ low).trans ?_
  rw [← finite_strict_complete_distance.rel_toReal_eq_rel, ← A.B.preserves_lattice_configuration_box_element π (E.atom_collection e), ← finite_strict_complete_distance.rel_toReal_eq_rank_diff (reduction_degree_bound E h e)]
  exact ENNReal.toReal_mono (finite_strict_complete_distance.rel_C_L_finite _ _) (distance_structure_entropy_decomposition_determinant.rel_monotone_map_le _ _ _ _)

theorem identity_lift_in_equivalence_class {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.e7_structure} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.lift_zmod_equidistribution_approximation π).M k} (h : E.matrix_family_local_compat π E') {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2}
    (hs : E'.bounded_prime_predicate (π.lift_zmod_equidistribution_approximation s, 1)) : E.bounded_prime_predicate ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.parameterized_level_map v 0 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * s + (E.parameterized_level_map v 0 1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, E.cast v, matrix_map_int_to_ring] using h₀
  simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, h.1 v, matrix_map_int_to_ring] using congrArg π.lift_zmod_equidistribution_approximation int

end reduction_measure_inequalities

open reduction_measure_inequalities in
theorem main_reduction_result : reduction_measure_inequalities := by
  intro A k E π E' s h hs'
  have hp := identity_lift_in_equivalence_class E h hs'
  have h_matrix_eq : E'.is_real_vector = E.is_real_vector := by rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, h.2.2, matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector]
  have hx : step_function_is_staircase (E'.box_sum_over_finite_set (π.lift_zmod_equidistribution_approximation s, 1)) 1 E.is_real_vector :=
    bounded_at_one_iff.2 (h_matrix_eq ▸ E'.step_id_on_valid hs' ▸ E'.bound_at_infinity hs'.1)
  have hy : step_function_is_staircase (A.field_map π (E.box_sum_over_finite_set ((s : A.F), 1))) 1 E.is_real_vector :=
    bounded_at_one_iff.2 (masking_structure.preserved_under_submodule_elimination_and_entropy_4 π (E.step_id_on_valid hp ▸ E.bound_at_infinity hp.1))
  have mean : (E'.box_sum_over_finite_set (π.lift_zmod_equidistribution_approximation s, 1)).step_mean = (A.field_map π (E.box_sum_over_finite_set ((s : A.F), 1))).step_mean := by
    rw [masking_structure.map_preserves_lattice_configuration_box_element_3, ← E.step_id_on_valid hp, ← E'.step_id_on_valid hs', E.equals_sum hp.1, E'.equals_sum hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact masking_structure.map_preserves_lattice_configuration_box_element_3 π (E.z v)
  have l1 : ∫ a, valued_lattice.rel ((E'.box_sum_over_finite_set (π.lift_zmod_equidistribution_approximation s, 1)).step a) ((A.field_map π (E.box_sum_over_finite_set ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (E'.atom_collection (j + 1)) - finite_strict_complete_distance.theta_log_map (E.atom_collection (j + 1))) := by
    rw [integral_of_step_function_via_riemann_sum one_pos (r := E.is_real_vector) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => valued_lattice.rel_zero_of_le (by rw [hy.scaled_component_has.low a (mul_one (E.is_real_vector : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => valued_lattice.rel_zero_of_le (by rw [hx.2.2 a (mul_one (E.is_real_vector : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [matrix_submodule_construction.sum_Ioc_reindex_matrix_submodule_construction_3 _
      fun a => valued_lattice.rel ((E'.box_sum_over_finite_set (π.lift_zmod_equidistribution_approximation s, 1)).step a) ((A.field_map π (E.box_sum_over_finite_set ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [masking_structure.red_step_commutes, matrix_submodule_construction.step_as_level_map E.tomatrix_step_function_data_structure hp, ← h_matrix_eq, matrix_submodule_construction.step_as_level_map E' hs']
    exact rank_drop_bound E h s _
  have law := (step_function_structure_entropy_decomposition_determinant.distance_bound_by_relative_integral hx.scaled_component_has hy.scaled_component_has).1
  rw [step_function_structure_entropy_decomposition_determinant.integral_abs_difference_equals_twice_relative_integral mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.is_real_vector.cast_nonneg (α := ℝ))]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
