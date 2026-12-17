module
public import Proofs.exponential_sum_evaluation
import Proofs.permutation_matrix_submodule_eval
import Proofs.submodule_relation_props

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_submodule_construction
open normed_smul_metric_space matroid_structure_entropy_decomposition_determinant_3 matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub
variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : bounded_matrix_family A k) {P : Nat.Primes} {E' E'' : matrix_step_function_data_structure (A.res P).M k}

theorem extension_uniqueness_matrix_submodule_construction (h : E.matrix_family_local_compat P E') (h' : E.matrix_family_local_compat P E'') : E' = E'' := by
  obtain ⟨hg, hz, hR⟩ := h
  obtain ⟨hg', hz', hR'⟩ := h'
  cases E'
  cases E''
  congr
  exacts [funext fun v => (hg v).trans (hg' v).symm, funext fun v => (hz v).trans (hz' v).symm,
    hR.trans hR'.symm]

private theorem torsion_implies_vanishing {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {z : M.F} {r : ℕ} (h : is_step_function_matrix_step_filtration_foundations z r) :
    z.bounded_support_step r := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => eq_top_iff.2 (hlo.ge.trans (z.anti ha)), fun a ha => eq_bot_iff.2 ?_⟩
  have hr : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hc a, ← hhi]
  exact z.anti (by exact_mod_cast hr)

theorem degree_preserved_under_substructure (h : E.matrix_family_local_compat P E') : E'.is_real_vector = E.is_real_vector := by simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, h.2.2]

theorem evaluation_lifts_to_integral_points (h : E.matrix_family_local_compat P E') {p : ℤ × ℤ} (hp : E'.bounded_prime_predicate (p.1, p.2)) : E.bounded_prime_predicate (imag_det_def p) := by
  obtain ⟨hp0, intertwining_structured_decomposition_partition_3⟩ := hp
  refine ⟨fun h0 => hp0 ?_, fun v boolean_component_weight => intertwining_structured_decomposition_partition_3 v ?_⟩
  · simp only [imag_det_def, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h0
    simp [h0.1, h0.2]
  · simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, imag_det_def, E.cast v, matrix_map_int_to_ring, Matrix.map_apply] at boolean_component_weight
    have hu : E.parameterized_level_map v 0 0 * p.1 + E.parameterized_level_map v 0 1 * p.2 = 0 := by exact_mod_cast boolean_component_weight
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, h.1 v, matrix_map_int_to_ring, Matrix.map_apply]
    exact_mod_cast congrArg (Int.cast : ℤ → algebraic_closure_zmod P) hu

def codimension_irreducible_component_dimension_3 (E' : matrix_step_function_data_structure (A.res P).M k) (e : ℕ) : ℝ := finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e)

theorem difference_nonneg (h : E.matrix_family_local_compat P E') (e : ℕ) : 0 ≤ codimension_irreducible_component_dimension_3 E E' e :=
  sub_nonneg.2 (by simpa [A.preserves_lattice_configuration_box_element] using finite_strict_complete_distance.rank_monotone_in_naturals (reduction_degree_bound E h e))

open Classical in
def energy_minus_max_def (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.matrix_family_local_compat P E' then ∑ j ∈ Finset.range (2 * E.is_real_vector), codimension_irreducible_component_dimension_3 E h.choose (j + 1) else 0

theorem sum_formula_for_invariant (h : E.matrix_family_local_compat P E') : energy_minus_max_def E P = ∑ j ∈ Finset.range (2 * E.is_real_vector), codimension_irreducible_component_dimension_3 E E' (j + 1) := by
  have hex : ∃ E'', E.matrix_family_local_compat P E'' := ⟨E', h⟩
  rw [energy_minus_max_def, dite_eq_left hex, extension_uniqueness_matrix_submodule_construction E hex.choose_spec h]

theorem invariant_nonneg (P : Nat.Primes) : 0 ≤ energy_minus_max_def E P := by
  unfold energy_minus_max_def
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => difference_nonneg E h.choose_spec (j + 1), le_rfl]

theorem mem_downward_closed (d : entropy_structure A) (P : Nat.Primes) :
    energy_minus_max_def E P ≤ ∑ j ∈ Finset.range (2 * E.is_real_vector), A.local_relative_measure P (matrix_from_cokernel E (j + 1)) (conditional_mid E (j + 1)) := by
  unfold energy_minus_max_def
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => evaluation_difference_bound_matrix_submodule_construction E d h.choose_spec (j + 1),
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem squared_norm_energy_shift (h : E.matrix_family_local_compat P E') {p : ℚ × ℚ} {p' : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    p_adic_norm_formula (E'.prime_power_vanishing.box_sum_over_finite_set p') ^ 2 = p_adic_norm_formula (E.prime_power_vanishing.box_sum_over_finite_set p) ^ 2 + 2 * energy_minus_max_def E P := by
  have hE := E.sum_bound_quadratic_identity hp
  have h_k_exists_3 := E'.sum_bound_quadratic_identity hp'
  simp only [degree_preserved_under_substructure E h, h.2.1, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_3, (A.res P).mass] at h_k_exists_3
  rw [A.mass] at hE
  simp only [sum_formula_for_invariant E h, codimension_irreducible_component_dimension_3, Finset.sum_sub_distrib]
  linarith

theorem rank_drop_bound (h : E.matrix_family_local_compat P E') (p : ℤ × ℤ) (e : ℕ) :
    valued_lattice.rel ((E'.atom_collection e).map (row_vector_from_pair ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.atom_collection e).map (row_vector_from_pair (imag_det_def p) e))) ≤ codimension_irreducible_component_dimension_3 E E' e := by
  have hq : matrix_map_int_to_ring ℚ (row_vector_from_pair p e) = row_vector_from_pair (imag_det_def p) e := pair_operation_commutes_with_ring_map (Int.castRingHom ℚ) p e
  have hK : matrix_map_int_to_ring (algebraic_closure_zmod P) (row_vector_from_pair p e) = row_vector_from_pair ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) e :=
    pair_operation_commutes_with_ring_map (Int.castRingHom (algebraic_closure_zmod P)) p e
  rw [← hq, ← hK]
  refine (valued_lattice.rel_antitone_right_submodule_relation_properties _ (A.image_map_matrix_compatibility P _ _).1).trans ?_
  rw [← finite_strict_complete_distance.rel_toReal_eq_rel]
  refine (ENNReal.toReal_mono (finite_strict_complete_distance.rel_C_L_finite _ _) (distance_structure_entropy_decomposition_determinant.rel_monotone_map_le _ _ _ _)).trans_eq ?_
  rw [finite_strict_complete_distance.rel_toReal_eq_rank_diff (reduction_degree_bound E h e), A.preserves_lattice_configuration_box_element]
  rfl

theorem step_as_level_map {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (D : matrix_step_function_data_structure M k) {p : K × K} (hp : D.bounded_prime_predicate p) (j : ℕ) :
    (D.box_sum_over_finite_set p).step (D.is_real_vector - j) = (D.atom_collection (j + 1)).map (row_vector_from_pair p (j + 1)) := by
  have hc : ⌈((D.is_real_vector : ℝ) - j)⌉ = (D.is_real_vector : ℤ) - j := by
    exact_mod_cast Int.ceil_intCast ((D.is_real_vector : ℤ) - j)
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_map_divisor_eval D hp, show D.property_R_monotone_with_params (D.is_real_vector - j) = j + 1 by simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.property_R_monotone_with_params, hc]; omega]

theorem squared_distance_energy_bound (h : E.matrix_family_local_compat P E') {p : ℤ × ℤ} (hp' : E'.bounded_prime_predicate (p.1, p.2)) :
    dist (A.field_map P (E.box_sum_over_finite_set (imag_det_def p))) (E'.box_sum_over_finite_set (p.1, p.2)) ^ 2 ≤ 4 * E.is_real_vector * energy_minus_max_def E P := by
  have hoff := evaluation_lifts_to_integral_points E h hp'
  have h_matrix_eq := degree_preserved_under_substructure E h
  have hxl : is_step_function_matrix_step_filtration_foundations (E'.box_sum_over_finite_set ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P))) E.is_real_vector :=
    h_matrix_eq ▸ E'.step_id_on_valid hp' ▸ E'.bound_at_infinity hp'.1
  have opaque_theorem_in_namespace_Y : is_step_function_matrix_step_filtration_foundations (A.field_map P (E.box_sum_over_finite_set (imag_det_def p))) E.is_real_vector :=
    E.step_id_on_valid hoff ▸ matroid_structure_entropy_decomposition_determinant_3.preserved_under_submodule_elimination_and_entropy_4 P (E.bound_at_infinity hoff.1)
  have h_sieve_weight_2 : step_function_structure_entropy_decomposition_determinant.step_mean (E'.box_sum_over_finite_set ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P))) =
      step_function_structure_entropy_decomposition_determinant.step_mean (A.field_map P (E.box_sum_over_finite_set (imag_det_def p))) := by
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_3, ← E.step_id_on_valid hoff, E.equals_sum hoff.1, ← E'.step_id_on_valid hp',
      E'.equals_sum hp'.1]
    simp only [h.2.1, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_3]
  have hxw := torsion_implies_vanishing hxl
  have hyw := torsion_implies_vanishing opaque_theorem_in_namespace_Y
  set x := E'.box_sum_over_finite_set ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P))
  set y := A.field_map P (E.box_sum_over_finite_set (imag_det_def p)) with hy
  have hsum : ∫ a, valued_lattice.rel (x.step a) (y.step a) ≤ energy_minus_max_def E P := by
    have h_shifted_arg_fin := integral_of_step_function_via_riemann_sum (f := fun a => valued_lattice.rel (x.step a) (y.step a)) one_pos
      (r := E.is_real_vector) (fun a => by simp only [div_one, one_mul]; rw [hxl.1 a, opaque_theorem_in_namespace_Y.1 a])
      (fun a ha => valued_lattice.rel_zero_of_le ((hyw.low a (by simpa using ha)).symm ▸ le_top))
      (fun a ha => valued_lattice.rel_zero_of_le ((hxw.high a (by simpa using ha)).symm ▸ bot_le))
    simp only [one_mul, mul_one] at h_shifted_arg_fin
    rw [h_shifted_arg_fin.trans (sum_Ioc_reindex_matrix_submodule_construction_3 E.is_real_vector fun a => valued_lattice.rel (x.step a) (y.step a)), sum_formula_for_invariant E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← h_matrix_eq, step_as_level_map E' hp' j, hy, matroid_structure_entropy_decomposition_determinant_3.red_step_commutes, h_matrix_eq, step_as_level_map E.tomatrix_step_function_data_structure hoff j]
    exact rank_drop_bound E h p (j + 1)
  have hd := (step_function_structure_entropy_decomposition_determinant.distance_bound_by_relative_integral hxw hyw).1
  rw [step_function_structure_entropy_decomposition_determinant.integral_abs_difference_equals_twice_relative_integral h_sieve_weight_2] at hd
  rw [dist_comm]
  nlinarith [(Nat.cast_nonneg E.is_real_vector : (0 : ℝ) ≤ E.is_real_vector)]

end matrix_submodule_construction
end entropy_decomposition_determinant
