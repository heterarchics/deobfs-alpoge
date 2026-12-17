import Proofs.padic_valuation_height_bound
import Proofs.lattice_sieve_nonzero
import Proofs.scaled_distance_bounds
import Proofs.stepped_point_degree_decomposition
import Proofs.orthogonal_pair_projection

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace edge_weight_invariant_properties

theorem energy_variance_identity (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p : A.F × A.F} (hp : E.twisted_all_steps_in_complement p) :
    norm_from_origin (E.ef p).shift_by_neg_mean ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.total_rank_sum), finite_strict_complete_distance.neg_log (E.atom_collection (e + 1)) -
        (2 * E.total_rank_sum + 1) * ∑ v, (E.z v).step_mean - E.total_rank_sum * (E.total_rank_sum + 1) * A.M.top_val - (∑ v, (E.z v).step_mean) ^ 2 := by
  have a := matrix_step_filtration_foundations.matrix_step_function_data_structure.quadratic_sum_formula E.tomatrix_step_function_data_structure hp.1
  have b := matrix_step_filtration_foundations.matrix_step_function_data_structure.euclidean_sequence_length_sum E.tomatrix_step_function_data_structure hp.1
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_identity_on_valid_points E.tomatrix_step_function_data_structure hp] at a b
  have hm : top_val (A.M.Sub Unit) = 1 := A.top_val
  rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomposition hm, b]
  linarith

theorem invariant_constant_on_edges (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p p' : A.F × A.F} (hp : E.twisted_all_steps_in_complement p) (hp' : E.twisted_all_steps_in_complement p') :
    norm_from_origin (E.ef p).shift_by_neg_mean = norm_from_origin (E.ef p').shift_by_neg_mean := by
  rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 (E.ef p).shift_by_neg_mean), ← Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 (E.ef p').shift_by_neg_mean),
    energy_variance_identity A E hp, energy_variance_identity A E hp']

end edge_weight_invariant_properties

open edge_weight_invariant_properties in
theorem opaque_implication (h_intro_16 : degree_bound_main_theorems.elliptic_integral_height_bounds) (operator_sum_decomp : degree_bound_main_theorems.padic_valuation_bound_summed) : prime_power_distance_bound_bilinear_form_box_bounds := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_matrix_eq : C.E.total_rank_sum = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, C.range]
  have hs0 : ∀ v, (0 : A.computable_with_exp_bound) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_twisted_steps : C.E.twisted_all_steps_in_complement (0, 1) := by simpa using degree_bound_main_assembly.sieve_nonzero_property.sqrt_2 C hs0
  have integral_closure_span_bound : A.finite_step_range_condition (C.E.ef (0, 1)) := by simpa [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef] using degree_bound_main_assembly.sieve_nonzero_property.fin C hs0
  have ideal_equals_truncation_under_degree_bound : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (C.E.ef (0, 1)) (k * R) := by simpa [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef] using degree_bound_main_assembly.sieve_nonzero_property.scaling_preserves_degree C hs0
  refine ⟨degree_bound_main_theorems.sum_to_real A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (h_intro_16 A C.E h_twisted_steps s).trans ?_
    have hD := A.depth_nonnegative integral_closure_span_bound
    have nonvanishing_log_representation : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [error_term_bound_sieve_bilinear_intersection_axioms, C.approximation_step_frobenius_approximation_convergence, h_matrix_eq, C.H_eq_via_subtype]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) nonvanishing_log_representation]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have eigenspace_decomposition_ad_eigenspace_trichotomy : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have transcendence_basis_implies_intermediate_field_generation : ∀ v, (((q : ℕ) ^ m : ℕ) : A.computable_with_exp_bound) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_twisted_all_steps : C.E.twisted_all_steps_in_complement ((u : A.F), 1) := by simpa [hu] using degree_bound_main_assembly.sieve_nonzero_property.sqrt_2 C transcendence_basis_implies_intermediate_field_generation
  have e0 : C.ef 0 = C.E.ef (0, 1) := by simp [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef]
  have e1 : C.ef ((q : ℕ) ^ m) = C.E.ef ((u : A.F), 1) := by simp [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef, hu]
  obtain ⟨z', cubic_polynomial_log_height_main_inequality, pair_to_vector_embedding, -, bound_g_plus_n_squared⟩ := A.approximate_scalar_multiple_existence integral_closure_span_bound (matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.exists_bounded ideal_equals_truncation_under_degree_bound) ((k : ℝ≥0)⁻¹)
  have h_step_filtration_2 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at pair_to_vector_embedding
  have G := operator_sum_decomp A C.E q h_twisted_steps eigenspace_decomposition_ad_eigenspace_trichotomy.ne' h_twisted_all_steps cubic_polynomial_log_height_main_inequality h_step_filtration_2
  rw [hvu] at G
  push_cast at G
  have norm_ratio_bound_special := matrix_step_filtration_foundations.norm_ratio_bound_special A.top_val C.E.tomatrix_step_function_data_structure hk 1 (by simp) (by simpa using h_twisted_steps) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) h_step_filtration_2
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at norm_ratio_bound_special
  have hm : top_val (A.M.Sub Unit) = 1 := A.top_val
  have short := step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance hm z' ((k : ℝ≥0)⁻¹ • C.E.ef (0, 1))
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps] at short
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean := norm_nonneg_normed_cone_structure_2 _
  have hQ : norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean ^ 2 / k - 2 * norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean ≤
      (C.E.h A.top_val).local_energy_density 1 z' (R + 1) - z'.step_mean * ∑ v, (C.E.z v).step_mean := by
    nlinarith [norm_ratio_bound_special, mul_le_mul_of_nonneg_right (short.trans bound_g_plus_n_squared) covering_property_fast_growing_bounds_algebraic]
  have hb : ((m : ℝ≥0) : ℝ) * ((norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k) ^ 2 - 2 * (norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k)) -
      2 * ((R : ℝ) + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k ≤
      (A.prime_subgroup q).b ((k : ℝ≥0)⁻¹ • C.E.ef ((u : A.F), 1)) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • z')) := by
    have h := (A.prime_subgroup q).b_scalar_linearity (k : ℝ≥0)⁻¹ 0 (C.E.ef ((u : A.F), 1)) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • z'))
    rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * degree_bound_main_theorems.sum_to_real A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_log_height_nonneg_4 : norm_from_origin ((k : ℝ≥0)⁻¹ • C.E.ef (0, 1)).shift_by_neg_mean = norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : norm_from_origin ((k : ℝ≥0)⁻¹ • C.E.ef ((u : A.F), 1)).shift_by_neg_mean = norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure, invariant_constant_on_edges A C.E h_twisted_all_steps h_twisted_steps, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := partition_degree_bounds.bounded_norm_le_radius hm (Nat.cast_nonneg _) (bounded_iff.2 ideal_equals_truncation_under_degree_bound)
    push_cast at h
    linarith
  have step := bounded_height_framework.E.implication_chain_framework.approximation_transfer_3.scaled_distance_bounds.linear_combination_nonnegativity (A.prime_subgroup q) _ _ z' (m : ℝ≥0) _ _ h_log_height_nonneg_4 hX1 bound_g_plus_n_squared hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have opaque_X_property_from_group_data : (m : ℝ) ^ 2 * (8 * (norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k) + 4) ≤ (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k) =
        4 * m * (R + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt opaque_X_property_from_group_data]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
