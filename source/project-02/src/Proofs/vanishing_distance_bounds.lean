import Proofs.local_height_descent_bounds
import Proofs.degree_bound_conclusions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

namespace distance_bound_with_functions
variable {A : masking_structure}

private theorem rank_drop_bound {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.pair_type_of_A_F} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.residue_map_abbrev π).M k} (h : E.compatible_restriction_predicate π E')
    (s q : A.computable_with_exp_bound) (e : ℕ) :
    valued_lattice.rel ((E'.atom_collection e).map (pair_to_monomial_matrix (π.residue_map_abbrev s, π.residue_map_abbrev q) e) : (A.residue_map_abbrev π).M.Sub Unit)
      (A.subgroup_map π ((E.atom_collection e).map (pair_to_monomial_matrix ((s : A.F), (q : A.F)) e))) ≤ finite_strict_complete_distance.neg_log (E'.atom_collection e) - finite_strict_complete_distance.neg_log (E.atom_collection e) := by
  have low := A.B.tate_data_axiom π (pair_to_monomial_matrix (s, q) e) (E.atom_collection e)
  rw [matrix_step_filtration_foundations.pair_fn_commutes_with_map, to_polynomial, matrix_step_filtration_foundations.pair_fn_commutes_with_map] at low
  refine (valued_lattice.rel_antimono_right _ low).trans ?_
  rw [← finite_strict_complete_distance.rel_toReal, ← A.B.preserves_lattice_configuration_box_element π (E.atom_collection e),
    ← finite_strict_complete_distance.rel_toReal_eq_rank_sub (degree_bound_main_assembly.reduction_measure_inequalities.reduction_mass_monotone E h e)]
  exact ENNReal.toReal_mono (finite_strict_complete_distance.rank_relation_finite _ _) (distance_structure_entropy_decomposition_determinant.rel_le_of_monotone_val_preserving _ _ _ _)


private theorem splitting_field_root_transfer {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.pair_type_of_A_F} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.residue_map_abbrev π).M k} (h : E.compatible_restriction_predicate π E')
    {s q : A.computable_with_exp_bound} (hs : E'.twisted_all_steps_in_complement (π.residue_map_abbrev s, π.residue_map_abbrev q)) : E.twisted_all_steps_in_complement ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.degree_shifted_map v 0 0 : A.computable_with_exp_bound) * s + (E.degree_shifted_map v 0 1 : A.computable_with_exp_bound) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.valuation_eventually_max, E.cast v, matrix_map_int_to_ring] using h₀
  simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.valuation_eventually_max, h.1 v, matrix_map_int_to_ring] using congrArg π.residue_map_abbrev int

private theorem main_reduction_result {k : ℕ} (E : A.B.bounded_matrix_family k) (π : A.pair_type_of_A_F) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.residue_map_abbrev π).M k) (s q : A.computable_with_exp_bound)
    (h : E.compatible_restriction_predicate π E') (hs' : E'.twisted_all_steps_in_complement (π.residue_map_abbrev s, π.residue_map_abbrev q)) :
    dist (A.fiber_map_x π (E.ef ((s : A.F), (q : A.F)))) (E'.ef (π.residue_map_abbrev s, π.residue_map_abbrev q)) ^ 2 ≤
      4 * E.total_rank_sum * ∑ j ∈ Finset.range (2 * E.total_rank_sum), (finite_strict_complete_distance.neg_log (E'.atom_collection (j + 1)) - finite_strict_complete_distance.neg_log (E.atom_collection (j + 1))) := by
  have hp := splitting_field_root_transfer E h hs'
  have h_matrix_eq : E'.total_rank_sum = E.total_rank_sum := by rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, h.2.2, matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum]
  have hx : step_function_is_staircase (E'.ef (π.residue_map_abbrev s, π.residue_map_abbrev q)) 1 E.total_rank_sum :=
    bounded_iff.2 (h_matrix_eq ▸ E'.step_identity_on_valid_points hs' ▸ E'.ratio_bound_at_origin hs'.1)
  have hy : step_function_is_staircase (A.fiber_map_x π (E.ef ((s : A.F), (q : A.F)))) 1 E.total_rank_sum :=
    bounded_iff.2 (masking_structure.preserved_under_submodule_elimination_and_entropy_2 π (E.step_identity_on_valid_points hp ▸ E.ratio_bound_at_origin hp.1))
  have mean : (E'.ef (π.residue_map_abbrev s, π.residue_map_abbrev q)).step_mean = (A.fiber_map_x π (E.ef ((s : A.F), (q : A.F)))).step_mean := by
    rw [masking_structure.map_preserves_lattice_configuration_box_element_3, ← E.step_identity_on_valid_points hp, ← E'.step_identity_on_valid_points hs', E.euclidean_sequence_length_sum hp.1, E'.euclidean_sequence_length_sum hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact masking_structure.map_preserves_lattice_configuration_box_element_3 π (E.z v)
  have l1 : ∫ a, valued_lattice.rel ((E'.ef (π.residue_map_abbrev s, π.residue_map_abbrev q)).step a)
      ((A.fiber_map_x π (E.ef ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.total_rank_sum), (finite_strict_complete_distance.neg_log (E'.atom_collection (j + 1)) - finite_strict_complete_distance.neg_log (E.atom_collection (j + 1))) := by
    rw [integral_step_function_as_sum_entropy_decomposition_determinant one_pos (r := E.total_rank_sum) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hy.exists_bounded.low a (mul_one (E.total_rank_sum : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hx.2.2 a (mul_one (E.total_rank_sum : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [matrix_submodule_construction.sum_Ioc_eq_sum_fin _ fun a => valued_lattice.rel ((E'.ef (π.residue_map_abbrev s, π.residue_map_abbrev q)).step a)
      ((A.fiber_map_x π (E.ef ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [masking_structure.proj_step_commutes, matrix_submodule_construction.derivation_step_map_identity E.tomatrix_step_function_data_structure hp, ← h_matrix_eq, matrix_submodule_construction.derivation_step_map_identity E' hs']
    exact rank_drop_bound E h s q _
  have law := (step_function_structure_entropy_decomposition_determinant.dist_squared_bound_by_copair_integral hx.exists_bounded hy.exists_bounded).1
  rw [step_function_structure_entropy_decomposition_determinant.integral_abs_diff_copair mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.total_rank_sum.cast_nonneg (α := ℝ))]

private theorem scalar_multiplication_commutes_with_evaluation {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.twisted_all_steps_in_complement p) : D.twisted_all_steps_in_complement (c • p) ∧ D.ef (c • p) = D.ef p := by
  have off : D.twisted_all_steps_in_complement (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.valuation_eventually_max, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.step_identity_on_valid_points off, ← D.step_identity_on_valid_points hp]
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (D.make_bound_element (D.top_index a)).scalar_multiplication_commutes_with_evaluation p hc)

end distance_bound_with_functions
open distance_bound_with_functions

theorem main_main_estimates_and_descent : distance_bound_with_functions := by
  intro A k R H N z C
  have rr : (C.E.total_rank_sum : ℝ) = k * R := by exact_mod_cast local_height_difference.rank_equals_kR C
  refine ⟨local_height_difference.defect_at_b C.E, local_height_difference.global_height_sum_at_prime C.E,
    ⟨local_height_difference.local_height_nonneg_local_height_difference degree_bound_main_assembly.main_valuation_sum_bound_result C.E, local_height_difference.height_sum_bounded_by_dim degree_bound_main_assembly.main_valuation_sum_bound_result C.E⟩,
    ⟨local_height_difference.global_height_sum_nonneg C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (local_height_difference.log_weighted_height_bound degree_bound_main_assembly.degree_lower_bound_with_prime_correction_conclusion C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.approximation_step_frobenius_approximation_convergence
    simp only [hz, C.H_eq_via_subtype, rr, error_term_bound_sieve_bilinear_intersection_axioms]
    have add_params : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := degree_bound_main_assembly.reduction_mod_prime_property_holds A C P hP
  have hE := hex.choose_spec
  have lift_zmod_eq : P.residue_map_abbrev (Q : A.computable_with_exp_bound) = (Q : algebraic_closure_zmod P.1) := by simp [Pair.residue_map_abbrev]
  have hc : (Q : algebraic_closure_zmod P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have h_lift_eq_2 : P.residue_map_abbrev s = (Q : algebraic_closure_zmod P.1) * σ.coeff 0 := by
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
  set s' : A.computable_with_exp_bound := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.computable_with_exp_bound) * s with h_s_def_4
  have lift_coeff_zero : P.residue_map_abbrev s' = σ.coeff 0 := by
    rw [h_s_def_4, map_mul, map_natCast, h_lift_eq_2, Nat.cast_pow, ← mul_assoc, h_q_pow_eq_one, one_mul]
  have h_twisted_steps_2 : hex.choose.twisted_all_steps_in_complement (P.residue_map_abbrev s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.valuation_eventually_max, hE.1 v, C.degree_shifted_map v, shear_update_and_product_bounds.pair_index_to_nat, lift_coeff_zero, sub_eq_add_neg] using hu
  have existence_special_eigenvector : (P.residue_map_abbrev s, P.residue_map_abbrev (Q : A.computable_with_exp_bound)) = (Q : algebraic_closure_zmod P.1) • (P.residue_map_abbrev s', (1 : algebraic_closure_zmod P.1)) := by
    rw [lift_coeff_zero, h_lift_eq_2, lift_zmod_eq]
    simp [Prod.smul_mk]
  obtain ⟨h_scalar_commutes, implication⟩ := scalar_multiplication_commutes_with_evaluation hex.choose (P.residue_map_abbrev s', 1) hc h_twisted_steps_2
  rw [← existence_special_eigenvector] at h_scalar_commutes implication
  have d := main_reduction_result C.E P hex.choose s (Q : A.computable_with_exp_bound) hE h_scalar_commutes
  have hres : constant_term_to_one_point σ = constant_term_to_one_point (P.2 s') := by
    simp only [constant_term_to_one_point]
    rw [← lift_coeff_zero]
    rfl
  have optimality_variance_bound := degree_bound_main_assembly.pairing_structure_instance A C P hex.choose s' hE inj h_twisted_steps_2
  rw [hres, optimality_variance_bound, ← implication, local_height_difference.local_height_difference_unfold C.E hex, ← rr]
  simpa [scaled_approximation] using d

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
