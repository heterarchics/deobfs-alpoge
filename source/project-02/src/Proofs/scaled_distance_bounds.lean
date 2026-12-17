import Proofs.implication_chain_framework_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.implication_chain_framework.approximation_transfer_3.scaled_distance_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.implication_chain_framework

theorem linear_combination_nonnegativity {L : Type} [valued_complete_lattice L] (v : valuation_subring_data_reduced_basis_valuation L) (x0 x1 z : step_function_structure_entropy_decomposition_determinant L) (m : ℝ≥0) (X c : ℝ)
    (h_log_height_nonneg_4 : norm_from_origin x0.shift_by_neg_mean = X) (hX1 : norm_from_origin x1.shift_by_neg_mean = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.scale_selection (m • z))) :
    dist (v.scale_selection (m • x0)) (v.scale_selection (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have schwarz_form_and_metric_smoothness : 0 ≤ X := h_log_height_nonneg_4 ▸ norm_nonneg_normed_cone_structure_2 _
  have m0 : (0 : ℝ) ≤ m := m.2
  have of_target : dist (v.scale_selection (m • x0)) (v.scale_selection (m • z)) ≤ 2 * m := by
    refine (v.norm_map_lipschitz_and_bilinear_bounds _ _).1.trans ?_
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    have h : dist x0.shift_by_neg_mean z.shift_by_neg_mean ≤ 2 := (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance v.sub_unit_has_trivial_valuation x0 z).trans ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.scale_selection (m • x0)) chain_of_boxes.o = m * X := by rw [v.norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure, h_log_height_nonneg_4]
  have ho : dist (v.scale_selection (m • z)) chain_of_boxes.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.scale_selection (m • z)) (v.scale_selection (m • x0)) chain_of_boxes.o, dist_comm (v.scale_selection (m • z)) (v.scale_selection (m • x0))]
  have hvol := (v.norm_map_lipschitz_and_bilinear_bounds (m • z) (m • z)).2.1
  have eval_right_branch := (v.parallelogram_and_inner_product_inequality (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.scale_selection (m • z)) = m * v.b x1 (v.scale_selection (m • z)) := by
    have h := v.b_scalar_linearity m 0 x1 (v.scale_selection (m • z))
    rwa [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] at h
  rw [bs, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure, hX1] at eval_right_branch
  have d0 := dist_nonneg (x := v.scale_selection (m • z)) (y := chain_of_boxes.o)
  have sq : dist (v.scale_selection (m • z)) chain_of_boxes.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.scale_selection (m • z)) (v.scale_selection (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.scale_selection (m • x0)) (v.scale_selection (m • z)) (v.scale_selection (m • x1))]

theorem from_hypotheses_scaled_distance_bounds (eval_linear_fiber_at_infinity : solution_element_property_implication_chain_framework) (evaluate_at_onepoint : implication_chains_a_b) (h_prop_image : prop_image_constant_weight) : scaled_distance_bounds := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have lift_condition_for_members : F.valid_encoding_structure_conditional_midpoint_protocol (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have h_twisted_steps := eval_linear_fiber_at_infinity F (0, 1) lift_condition_for_members
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.local_contribution F.E (by simpa [int_pair_to_rat_pair] using h_twisted_steps)
  have h_matrix_eq : F.E.total_rank_sum = k * ρ := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.approximation_step_frobenius_approximation_convergence]; exact d.degree_invariant_under_torsor _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_matrix_eq, F.H_eq_via_subtype, geometric_setup_linear_recurrence_and_polynomial_bounds.step_integral]
    push_cast
    ring
  dsimp only
  have h_encoding_cond : F.valid_encoding_structure_conditional_midpoint_protocol ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have h_twisted_all_steps := eval_linear_fiber_at_infinity F ((u : ℤ), 1) h_encoding_cond
  obtain ⟨integral_closure_span_bound, ideal_equals_truncation_under_degree_bound, -, -⟩ := evaluate_at_onepoint F S (0, 1) hy lift_condition_for_members
  obtain ⟨z, cubic_polynomial_log_height_main_inequality, -, bound_g_plus_n_squared, pair_to_vector_embedding⟩ := asymptotic_bounds_and_scaling.kernel_eq_image_pi_smul d integral_closure_span_bound ((k : ℝ≥0)⁻¹)
  have h_step_filtration_2 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z (ρ + 1) := by
    have h := pair_to_vector_embedding _ ideal_equals_truncation_under_degree_bound
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [int_pair_to_rat_pair] using h_twisted_all_steps) cubic_polynomial_log_height_main_inequality h_step_filtration_2
  have norm_ratio_bound_special := matrix_step_filtration_foundations.norm_ratio_bound_special A.mass F.E.tomatrix_step_function_data_structure hk 1 (by simp) (by simpa [int_pair_to_rat_pair] using h_twisted_steps) k (by simp) (by positivity) z (ρ + 1) h_step_filtration_2
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at norm_ratio_bound_special
  have short := step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (A.pl ℓ).sub_unit_has_trivial_valuation z ((k : ℝ≥0)⁻¹ • F.E.ef (0, 1))
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps] at short
  have e0 : F.ef (0, 1) = F.E.ef (0, 1) := by simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.ef, int_pair_to_rat_pair, Int.cast_zero, Int.cast_one]
  have e1 : F.ef ((u : ℤ), 1) = F.E.ef (((u : ℤ) : ℚ), 1) := by simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.ef, int_pair_to_rat_pair, Int.cast_one]
  have h_dist_bound_7 : dist z ((k : ℝ≥0)⁻¹ • F.E.ef (0, 1)) ≤ 2 := by rw [← e0]; exact bound_g_plus_n_squared
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ norm_from_origin (F.E.ef (0, 1)).shift_by_neg_mean := norm_nonneg_normed_cone_structure_2 _
  have hQ : norm_from_origin (F.E.ef (0, 1)).shift_by_neg_mean ^ 2 / k - 2 * norm_from_origin (F.E.ef (0, 1)).shift_by_neg_mean ≤
      (F.E.h A.mass).local_energy_density 1 z (ρ + 1) - z.step_mean * ∑ v, (F.E.z v).step_mean := by
    nlinarith [norm_ratio_bound_special, mul_le_mul_of_nonneg_right (short.trans h_dist_bound_7) covering_property_fast_growing_bounds_algebraic]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((norm_from_origin (F.ef (0, 1)).shift_by_neg_mean / k) ^ 2 - 2 * (norm_from_origin (F.ef (0, 1)).shift_by_neg_mean / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.ef ((u : ℤ), 1)) ((A.pl ℓ).scale_selection (m • z)) := by
    have h := (A.pl ℓ).b_scalar_linearity (k : ℝ≥0)⁻¹ 0 (F.ef ((u : ℤ), 1)) ((A.pl ℓ).scale_selection (m • z))
    rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (norm_from_origin (F.E.ef (0, 1)).shift_by_neg_mean ^ 2 / k - 2 * norm_from_origin (F.E.ef (0, 1)).shift_by_neg_mean) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.ef (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).scale_selection (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_log_height_nonneg_4 : norm_from_origin ((k : ℝ≥0)⁻¹ • F.ef (0, 1)).shift_by_neg_mean = norm_from_origin (F.ef (0, 1)).shift_by_neg_mean / k := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : norm_from_origin ((k : ℝ≥0)⁻¹ • F.ef ((u : ℤ), 1)).shift_by_neg_mean = norm_from_origin (F.ef (0, 1)).shift_by_neg_mean / k := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure, h_prop_image F _ _ h_encoding_cond lift_condition_for_members, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (linear_combination_nonnegativity (A.pl ℓ) _ _ z m _ _ h_log_height_nonneg_4 hX1 bound_g_plus_n_squared hb).trans (le_of_eq ?_)
  congr 2
  ring

theorem implication_chain_d_holds : prop_implication_chain_d_implication_chain_framework := fun _ _ _ eval_linear_fiber_at_infinity evaluate_at_onepoint h_prop_image => from_hypotheses_scaled_distance_bounds eval_linear_fiber_at_infinity evaluate_at_onepoint h_prop_image

end bounded_height_framework.E.implication_chain_framework.approximation_transfer_3.scaled_distance_bounds
