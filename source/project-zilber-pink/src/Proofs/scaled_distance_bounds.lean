import Proofs.implication_chain_framework

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.implication_chain_framework.polynomial_function_family.scaled_distance_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.structure_lt_m bounded_height_framework.E.implication_chain_framework

theorem to_transfer_data {L : Type} [valued_complete_lattice L] (v : theory_with_continuous_lub L) (x0 x1 z : step_function_structure_entropy_decomposition_determinant L) (m : ℝ≥0) (X c : ℝ)
    (h_log_height_nonneg_3 : p_adic_norm_formula x0.is_rat_of = X) (hX1 : p_adic_norm_formula x1.is_rat_of = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.nonunit_iff_valuation_lt_one (m • z))) :
    dist (v.nonunit_iff_valuation_lt_one (m • x0)) (v.nonunit_iff_valuation_lt_one (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have schwarz_form_and_metric_smoothness : 0 ≤ X := h_log_height_nonneg_3 ▸ norm_nonneg_normed_cone_structure_3 _
  have m0 : (0 : ℝ) ≤ m := m.2
  have Z_satisfies_relation : dist (v.nonunit_iff_valuation_lt_one (m • x0)) (v.nonunit_iff_valuation_lt_one (m • z)) ≤ 2 * m := by
    refine (v.g_lipschitz_and_bilinear_bound _ _).1.trans ?_
    rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_nnreal]
    have h : dist x0.is_rat_of z.is_rat_of ≤ 2 := (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist v.sub_unit_trivial x0 z).trans ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.nonunit_iff_valuation_lt_one (m • x0)) chain_of_boxes.o = m * X := by rw [v.dist_projection_to_origin_eq_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_nnreal, h_log_height_nonneg_3]
  have ho : dist (v.nonunit_iff_valuation_lt_one (m • z)) chain_of_boxes.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.nonunit_iff_valuation_lt_one (m • z)) (v.nonunit_iff_valuation_lt_one (m • x0)) chain_of_boxes.o, dist_comm (v.nonunit_iff_valuation_lt_one (m • z)) (v.nonunit_iff_valuation_lt_one (m • x0))]
  have hvol := (v.g_lipschitz_and_bilinear_bound (m • z) (m • z)).2.1
  have eval_right_branch := (v.inner_product_and_distance_inequality (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.nonunit_iff_valuation_lt_one (m • z)) = m * v.b x1 (v.nonunit_iff_valuation_lt_one (m • z)) := by
    have h := v.b_scales_linearly m 0 x1 (v.nonunit_iff_valuation_lt_one (m • z))
    rwa [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h
  rw [bs, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_nnreal, hX1] at eval_right_branch
  have d0 := dist_nonneg (x := v.nonunit_iff_valuation_lt_one (m • z)) (y := chain_of_boxes.o)
  have sq : dist (v.nonunit_iff_valuation_lt_one (m • z)) chain_of_boxes.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.nonunit_iff_valuation_lt_one (m • z)) (v.nonunit_iff_valuation_lt_one (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.nonunit_iff_valuation_lt_one (m • x0)) (v.nonunit_iff_valuation_lt_one (m • z)) (v.nonunit_iff_valuation_lt_one (m • x1))]

theorem from_hypotheses_scaled_distance_bounds (eval_linear_fiber_at_infinity : solution_element_property_implication_chain_framework) (evaluate_at_onepoint : implication_chains_a_b) (h_prop_image : prop_image_constant_weight) : scaled_distance_bounds := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have lift_condition_for_members : F.base_change_data (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have h_twisted_steps := eval_linear_fiber_at_infinity F (0, 1) lift_condition_for_members
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.local_contribution F.E (by simpa [imag_det_def] using h_twisted_steps)
  have h_matrix_eq : F.E.is_real_vector = k * ρ := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.scaled_ker_projection]; exact d.degree_invariant_under_torsor _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_matrix_eq, F.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3, theta_structure_torus_fourier_theta_series.step_integral]
    push_cast
    ring
  dsimp only
  have h_encoding_cond : F.base_change_data ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have h_twisted_all_steps := eval_linear_fiber_at_infinity F ((u : ℤ), 1) h_encoding_cond
  obtain ⟨torsion_element_power_in_j, ideal_equals_truncation_under_degree_bound, -, -⟩ := evaluate_at_onepoint F S (0, 1) hy lift_condition_for_members
  obtain ⟨z, frobenius_lift_degree_bound_result, -, mk_derivative_from_leibniz, int_seq_to_bounded_denom⟩ := asymptotic_bounds_and_scaling.scaling_approximation_existence d torsion_element_power_in_j ((k : ℝ≥0)⁻¹)
  have h_step_filtration_2 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z (ρ + 1) := by
    have h := int_seq_to_bounded_denom _ ideal_equals_truncation_under_degree_bound
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [imag_det_def] using h_twisted_all_steps) frobenius_lift_degree_bound_result h_step_filtration_2
  have matrix_entry_bound_conjTranspose := matrix_step_filtration_foundations.matrix_entry_bound_conjTranspose A.mass F.E.tomatrix_step_function_data_structure hk 1 (by simp) (by simpa [imag_det_def] using h_twisted_steps) k (by simp) (by positivity) z (ρ + 1) h_step_filtration_2
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at matrix_entry_bound_conjTranspose
  have short := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (A.pl ℓ).sub_unit_trivial z ((k : ℝ≥0)⁻¹ • F.E.box_sum_over_finite_set (0, 1))
  rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps] at short
  have e0 : F.box_sum_over_finite_set (0, 1) = F.E.box_sum_over_finite_set (0, 1) := by simp only [theta_structure_torus_fourier_theta_series.box_sum_over_finite_set, imag_det_def, Int.cast_zero, Int.cast_one]
  have e1 : F.box_sum_over_finite_set ((u : ℤ), 1) = F.E.box_sum_over_finite_set (((u : ℤ) : ℚ), 1) := by simp only [theta_structure_torus_fourier_theta_series.box_sum_over_finite_set, imag_det_def, Int.cast_one]
  have h_dist_bound_10 : dist z ((k : ℝ≥0)⁻¹ • F.E.box_sum_over_finite_set (0, 1)) ≤ 2 := by rw [← e0]; exact mk_derivative_from_leibniz
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ p_adic_norm_formula (F.E.box_sum_over_finite_set (0, 1)).is_rat_of := norm_nonneg_normed_cone_structure_3 _
  have hQ : p_adic_norm_formula (F.E.box_sum_over_finite_set (0, 1)).is_rat_of ^ 2 / k - 2 * p_adic_norm_formula (F.E.box_sum_over_finite_set (0, 1)).is_rat_of ≤
      (F.E.h A.mass).local_energy_density 1 z (ρ + 1) - z.step_mean * ∑ v, (F.E.z v).step_mean := by
    nlinarith [matrix_entry_bound_conjTranspose, mul_le_mul_of_nonneg_right (short.trans h_dist_bound_10) covering_property_fast_growing_bounds_algebraic]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((p_adic_norm_formula (F.box_sum_over_finite_set (0, 1)).is_rat_of / k) ^ 2 - 2 * (p_adic_norm_formula (F.box_sum_over_finite_set (0, 1)).is_rat_of / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.box_sum_over_finite_set ((u : ℤ), 1)) ((A.pl ℓ).nonunit_iff_valuation_lt_one (m • z)) := by
    have h := (A.pl ℓ).b_scales_linearly (k : ℝ≥0)⁻¹ 0 (F.box_sum_over_finite_set ((u : ℤ), 1)) ((A.pl ℓ).nonunit_iff_valuation_lt_one (m • z))
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (p_adic_norm_formula (F.E.box_sum_over_finite_set (0, 1)).is_rat_of ^ 2 / k - 2 * p_adic_norm_formula (F.E.box_sum_over_finite_set (0, 1)).is_rat_of) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.box_sum_over_finite_set (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).nonunit_iff_valuation_lt_one (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_log_height_nonneg_3 : p_adic_norm_formula ((k : ℝ≥0)⁻¹ • F.box_sum_over_finite_set (0, 1)).is_rat_of = p_adic_norm_formula (F.box_sum_over_finite_set (0, 1)).is_rat_of / k := by
    rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_nnreal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : p_adic_norm_formula ((k : ℝ≥0)⁻¹ • F.box_sum_over_finite_set ((u : ℤ), 1)).is_rat_of = p_adic_norm_formula (F.box_sum_over_finite_set (0, 1)).is_rat_of / k := by
    rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_nnreal, h_prop_image F _ _ h_encoding_cond lift_condition_for_members, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (to_transfer_data (A.pl ℓ) _ _ z m _ _ h_log_height_nonneg_3 hX1 mk_derivative_from_leibniz hb).trans (le_of_eq ?_)
  congr 2
  ring

theorem implication_chain_d_holds : prop_implication_chain_d_implication_chain_framework := fun _ _ _ eval_linear_fiber_at_infinity evaluate_at_onepoint h_prop_image => from_hypotheses_scaled_distance_bounds eval_linear_fiber_at_infinity evaluate_at_onepoint h_prop_image

end bounded_height_framework.E.implication_chain_framework.polynomial_function_family.scaled_distance_bounds
