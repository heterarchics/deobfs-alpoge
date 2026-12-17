import Proofs.padic_valuation_height_bound
import Proofs.lattice_sieve_nonzero
import Proofs.scaled_distance_bounds
import Proofs.step_projection_volume
import Proofs.projection_orth_decomp

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace edge_weight_invariant_properties

theorem energy_variance_identity (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p : A.F × A.F} (hp : E.bounded_prime_predicate p) :
    p_adic_norm_formula (E.box_sum_over_finite_set p).is_rat_of ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.is_real_vector), finite_strict_complete_distance.theta_log_map (E.atom_collection (e + 1)) -
        (2 * E.is_real_vector + 1) * ∑ v, (E.z v).step_mean - E.is_real_vector * (E.is_real_vector + 1) * A.M.lift_sum_formula - (∑ v, (E.z v).step_mean) ^ 2 := by
  have a := matrix_step_filtration_foundations.matrix_step_function_data_structure.sum_bound_quadratic_identity E.tomatrix_step_function_data_structure hp.1
  have b := matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum E.tomatrix_step_function_data_structure hp.1
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E.tomatrix_step_function_data_structure hp] at a b
  have hm : lift_sum_formula (A.M.Sub Unit) = 1 := A.lift_sum_formula
  rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm, b]
  linarith

theorem constant_on_nonzero (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p p' : A.F × A.F} (hp : E.bounded_prime_predicate p) (hp' : E.bounded_prime_predicate p') :
    p_adic_norm_formula (E.box_sum_over_finite_set p).is_rat_of = p_adic_norm_formula (E.box_sum_over_finite_set p').is_rat_of := by
  rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 (E.box_sum_over_finite_set p).is_rat_of), ← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 (E.box_sum_over_finite_set p').is_rat_of),
    energy_variance_identity A E hp, energy_variance_identity A E hp']

end edge_weight_invariant_properties

open edge_weight_invariant_properties in
theorem opaque_implication (h_intro_16 : degree_bound_main_theorems.elliptic_integral_height_bounds) (operator_sum_decomp : degree_bound_main_theorems.padic_valuation_bound_summed) : prime_power_distance_bound_bilinear_form_box_bounds := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_matrix_eq : C.E.is_real_vector = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, C.range]
  have hs0 : ∀ v, (0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_twisted_steps : C.E.bounded_prime_predicate (0, 1) := by simpa using degree_bound_main_assembly.sieve_nonzero_property.identity_lift_in_equivalence_class C hs0
  have torsion_element_power_in_j : A.finite_step_range_condition (C.E.box_sum_over_finite_set (0, 1)) := by simpa [masking_structure.step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set] using degree_bound_main_assembly.sieve_nonzero_property.fin C hs0
  have ideal_equals_truncation_under_degree_bound : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (C.E.box_sum_over_finite_set (0, 1)) (k * R) := by simpa [masking_structure.step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set] using degree_bound_main_assembly.sieve_nonzero_property.eval_point_bounded_by_kR C hs0
  refine ⟨degree_bound_main_theorems.sum_to_real A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (h_intro_16 A C.E h_twisted_steps s).trans ?_
    have hD := A.D_nonneg_witness_weighted_valuation torsion_element_power_in_j
    have nonvanishing_log_representation : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [error_term_bound_sieve_bilinear_intersection_axioms, C.scaled_ker_projection, h_matrix_eq, C.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) nonvanishing_log_representation]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have eigenspace_decomposition_ad_eigenspace_trichotomy : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have transcendence_basis_implies_intermediate_field_generation : ∀ v, (((q : ℕ) ^ m : ℕ) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_twisted_all_steps : C.E.bounded_prime_predicate ((u : A.F), 1) := by simpa [hu] using degree_bound_main_assembly.sieve_nonzero_property.identity_lift_in_equivalence_class C transcendence_basis_implies_intermediate_field_generation
  have e0 : C.box_sum_over_finite_set 0 = C.E.box_sum_over_finite_set (0, 1) := by simp [masking_structure.step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set]
  have e1 : C.box_sum_over_finite_set ((q : ℕ) ^ m) = C.E.box_sum_over_finite_set ((u : A.F), 1) := by simp [masking_structure.step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, hu]
  obtain ⟨z', frobenius_lift_degree_bound_result, int_seq_to_bounded_denom, -, mk_derivative_from_leibniz⟩ := A.approximation_with_height_control torsion_element_power_in_j (matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.scaled_component_has ideal_equals_truncation_under_degree_bound) ((k : ℝ≥0)⁻¹)
  have h_step_filtration_2 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at int_seq_to_bounded_denom
  have G := operator_sum_decomp A C.E q h_twisted_steps eigenspace_decomposition_ad_eigenspace_trichotomy.ne' h_twisted_all_steps frobenius_lift_degree_bound_result h_step_filtration_2
  rw [hvu] at G
  push_cast at G
  have matrix_entry_bound_conjTranspose := matrix_step_filtration_foundations.matrix_entry_bound_conjTranspose A.lift_sum_formula C.E.tomatrix_step_function_data_structure hk 1 (by simp) (by simpa using h_twisted_steps) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) h_step_filtration_2
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at matrix_entry_bound_conjTranspose
  have hm : lift_sum_formula (A.M.Sub Unit) = 1 := A.lift_sum_formula
  have short := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm z' ((k : ℝ≥0)⁻¹ • C.E.box_sum_over_finite_set (0, 1))
  rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps] at short
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ p_adic_norm_formula (C.E.box_sum_over_finite_set (0, 1)).is_rat_of := norm_nonneg_normed_cone_structure_3 _
  have hQ : p_adic_norm_formula (C.E.box_sum_over_finite_set (0, 1)).is_rat_of ^ 2 / k - 2 * p_adic_norm_formula (C.E.box_sum_over_finite_set (0, 1)).is_rat_of ≤
      (C.E.h A.lift_sum_formula).local_energy_density 1 z' (R + 1) - z'.step_mean * ∑ v, (C.E.z v).step_mean := by
    nlinarith [matrix_entry_bound_conjTranspose, mul_le_mul_of_nonneg_right (short.trans mk_derivative_from_leibniz) covering_property_fast_growing_bounds_algebraic]
  have hb : ((m : ℝ≥0) : ℝ) * ((p_adic_norm_formula (C.E.box_sum_over_finite_set (0, 1)).is_rat_of / k) ^ 2 - 2 * (p_adic_norm_formula (C.E.box_sum_over_finite_set (0, 1)).is_rat_of / k)) -
      2 * ((R : ℝ) + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k ≤
      (A.filter_add_step q).b ((k : ℝ≥0)⁻¹ • C.E.box_sum_over_finite_set ((u : A.F), 1)) ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • z')) := by
    have h := (A.filter_add_step q).b_scales_linearly (k : ℝ≥0)⁻¹ 0 (C.E.box_sum_over_finite_set ((u : A.F), 1)) ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • z'))
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * degree_bound_main_theorems.sum_to_real A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_log_height_nonneg_3 : p_adic_norm_formula ((k : ℝ≥0)⁻¹ • C.E.box_sum_over_finite_set (0, 1)).is_rat_of = p_adic_norm_formula (C.E.box_sum_over_finite_set (0, 1)).is_rat_of / k := by
    rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_nnreal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : p_adic_norm_formula ((k : ℝ≥0)⁻¹ • C.E.box_sum_over_finite_set ((u : A.F), 1)).is_rat_of = p_adic_norm_formula (C.E.box_sum_over_finite_set (0, 1)).is_rat_of / k := by
    rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_nnreal, constant_on_nonzero A C.E h_twisted_all_steps h_twisted_steps, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : p_adic_norm_formula (C.E.box_sum_over_finite_set (0, 1)).is_rat_of / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := partition_degree_bounds.bounded_implies_diameter_bound hm (Nat.cast_nonneg _) (bounded_at_one_iff.2 ideal_equals_truncation_under_degree_bound)
    push_cast at h
    linarith
  have step := bounded_height_framework.E.implication_chain_framework.polynomial_function_family.scaled_distance_bounds.to_transfer_data (A.filter_add_step q) _ _ z' (m : ℝ≥0) _ _ h_log_height_nonneg_3 hX1 mk_derivative_from_leibniz hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have opaque_X_property_from_group_data : (m : ℝ) ^ 2 * (8 * (p_adic_norm_formula (C.E.box_sum_over_finite_set (0, 1)).is_rat_of / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (p_adic_norm_formula (C.E.box_sum_over_finite_set (0, 1)).is_rat_of / k) + 4) ≤ (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k) =
        4 * m * (R + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt opaque_X_property_from_group_data]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
