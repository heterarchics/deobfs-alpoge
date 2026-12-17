import Proofs.reduction_valuation_bound

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace reduction_measure_inequalities
variable {A : masking_structure}

theorem red_inf_le_inf_map (π : A.homogeneous_prime_annihilator) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.computable_with_exp_bound) (S : A.M.Sub κ) :
    A.B.red π (S.reindex_T (quotient_alg_hom_cyclotomic_quotient_ring_construction t)) ≤ (A.B.red π S).reindex_T (t.map π.project_x) := by
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_le_comap_iff]
  exact (A.B.tate_data_axiom π t _).trans ((A.B.red π).monotone (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_map_le_submodule_lattice_operations _ _))

theorem red_lam_inequality (π : A.homogeneous_prime_annihilator) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (matrix_submodule_construction.lam z R) ≤ matrix_submodule_construction.lam (fun v => A.fiber_map_x π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := red_inf_le_inf_map π (fun (_ : Unit) i => if i = j then (1 : A.computable_with_exp_bound) else 0) ((z j.1).step (R j.1 - j.2))
  have e₁ : quotient_alg_hom_cyclotomic_quotient_ring_construction (fun (_ : Unit) i => if i = j then (1 : A.computable_with_exp_bound) else 0) = fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [quotient_alg_hom_cyclotomic_quotient_ring_construction, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.computable_with_exp_bound) else 0) π.project_x =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem reduction_mass_monotone {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.homogeneous_prime_annihilator} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.project_x π).M k} (h : E.ring_hom_on_valuation_subring π E') (e : ℕ) :
    A.B.red π (E.atom_collection e) ≤ E'.atom_collection e := by
  rw [matrix_submodule_construction.decomposition_eval_eq_infimum E.tomatrix_step_function_data_structure E.cast E.one, matrix_submodule_construction.decomposition_eval_eq_infimum E' h.1 E.one, h.2.2, funext h.2.1]
  have h₁ := red_inf_le_inf_map π (matrix_map_int_to_ring A.computable_with_exp_bound (matrix_submodule_construction.co E.degree_shifted_map E.R e)) (matrix_submodule_construction.lam E.z E.R)
  have e₁ : quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_map_int_to_ring A.computable_with_exp_bound (matrix_submodule_construction.co E.degree_shifted_map E.R e)) = matrix_map_int_to_ring A.F (matrix_submodule_construction.co E.degree_shifted_map E.R e) := by
    ext i j
    simp [quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_map_int_to_ring]
  have e₂ : (matrix_map_int_to_ring A.computable_with_exp_bound (matrix_submodule_construction.co E.degree_shifted_map E.R e)).map π.project_x = matrix_map_int_to_ring _ (matrix_submodule_construction.co E.degree_shifted_map E.R e) := by
    ext i j
    simp [matrix_map_int_to_ring]
  rw [e₁, e₂] at h₁
  exact h₁.trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono _ (red_lam_inequality π E.z E.R))

theorem rank_drop_bound {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.homogeneous_prime_annihilator} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.project_x π).M k} (h : E.ring_hom_on_valuation_subring π E') (s : A.computable_with_exp_bound)
    (e : ℕ) :
    valued_lattice.rel ((E'.atom_collection e).map (pair_to_monomial_matrix (π.project_x s, 1) e) : (A.project_x π).M.Sub Unit)
      (A.subgroup_map π ((E.atom_collection e).map (pair_to_monomial_matrix ((s : A.F), 1) e))) ≤ finite_strict_complete_distance.r_log_bound (E'.atom_collection e) - finite_strict_complete_distance.r_log_bound (E.atom_collection e) := by
  have low := A.B.tate_data_axiom π (pair_to_monomial_matrix (s, 1) e) (E.atom_collection e)
  rw [matrix_step_filtration_foundations.pair_fn_commutes_with_map, quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_step_filtration_foundations.pair_fn_commutes_with_map, map_one, map_one] at low
  refine (valued_lattice.rel_antimono_right _ low).trans ?_
  rw [← finite_strict_complete_distance.rel_toReal, ← A.B.preserves_lattice_configuration_box_element π (E.atom_collection e), ← finite_strict_complete_distance.rel_toReal_eq_rank_sub (reduction_mass_monotone E h e)]
  exact ENNReal.toReal_mono (finite_strict_complete_distance.rank_relation_finite _ _) (distance_structure_entropy_decomposition_determinant.rel_le_of_monotone_val_preserving _ _ _ _)

theorem sqrt_2 {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.homogeneous_prime_annihilator} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.project_x π).M k} (h : E.ring_hom_on_valuation_subring π E') {s : A.computable_with_exp_bound}
    (hs : E'.exists_nonvanishing_homogeneous (π.project_x s, 1)) : E.exists_nonvanishing_homogeneous ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.degree_shifted_map v 0 0 : A.computable_with_exp_bound) * s + (E.degree_shifted_map v 0 1 : A.computable_with_exp_bound) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_map_preserves_reduction, E.cast v, matrix_map_int_to_ring] using h₀
  simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_map_preserves_reduction, h.1 v, matrix_map_int_to_ring] using congrArg π.project_x int

end reduction_measure_inequalities

open reduction_measure_inequalities in
theorem main_reduction_result : reduction_measure_inequalities := by
  intro A k E π E' s h hs'
  have hp := sqrt_2 E h hs'
  have h_matrix_eq : E'.is_real_vector = E.is_real_vector := by rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, h.2.2, matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector]
  have hx : step_function_is_staircase (E'.ef (π.project_x s, 1)) 1 E.is_real_vector :=
    bounded_iff.2 (h_matrix_eq ▸ E'.step_identity_on_valid_points hs' ▸ E'.ratio_bound_at_origin hs'.1)
  have hy : step_function_is_staircase (A.fiber_map_x π (E.ef ((s : A.F), 1))) 1 E.is_real_vector :=
    bounded_iff.2 (masking_structure.preserved_under_submodule_elimination_and_entropy_2 π (E.step_identity_on_valid_points hp ▸ E.ratio_bound_at_origin hp.1))
  have mean : (E'.ef (π.project_x s, 1)).step_mean = (A.fiber_map_x π (E.ef ((s : A.F), 1))).step_mean := by
    rw [masking_structure.map_preserves_lattice_configuration_box_element_3, ← E.step_identity_on_valid_points hp, ← E'.step_identity_on_valid_points hs', E.euclidean_sequence_length_sum hp.1, E'.euclidean_sequence_length_sum hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact masking_structure.map_preserves_lattice_configuration_box_element_3 π (E.z v)
  have l1 : ∫ a, valued_lattice.rel ((E'.ef (π.project_x s, 1)).step a) ((A.fiber_map_x π (E.ef ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.is_real_vector), (finite_strict_complete_distance.r_log_bound (E'.atom_collection (j + 1)) - finite_strict_complete_distance.r_log_bound (E.atom_collection (j + 1))) := by
    rw [integral_step_function_as_sum_entropy_decomposition_determinant one_pos (r := E.is_real_vector) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hy.exists_bounded.low a (mul_one (E.is_real_vector : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hx.2.2 a (mul_one (E.is_real_vector : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [matrix_submodule_construction.sum_Ioc_eq_sum_fin _
      fun a => valued_lattice.rel ((E'.ef (π.project_x s, 1)).step a) ((A.fiber_map_x π (E.ef ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [masking_structure.proj_step_commutes, matrix_submodule_construction.derivation_step_map_identity E.tomatrix_step_function_data_structure hp, ← h_matrix_eq, matrix_submodule_construction.derivation_step_map_identity E' hs']
    exact rank_drop_bound E h s _
  have law := (step_function_structure_entropy_decomposition_determinant.dist_squared_bound_by_copair_integral hx.exists_bounded hy.exists_bounded).1
  rw [step_function_structure_entropy_decomposition_determinant.integral_abs_diff_copair mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.is_real_vector.cast_nonneg (α := ℝ))]

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
