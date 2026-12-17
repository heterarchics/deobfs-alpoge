import Proofs.height_degree_density_filter
import Proofs.lattice_distance_structure_2

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.density_approximation_sieve

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space multivariate_polynomial_homogeneous.lattice_approximation

def p_adic_distance_bound : Prop :=
  ∀ {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_field_index} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : translation_data_structure Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ}
        (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n),
    A.finite_step_range_condition y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.height_bound_expression_translation_point_helpers S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).scale_selection (m • (k : ℝ≥0)⁻¹ • F.extract_z_component (0, 1)))
            ((A.pl ℓ).scale_selection (m • (k : ℝ≥0)⁻¹ • F.extract_z_component ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (norm_from_origin (F.extract_z_component (0, 1)).shift_by_neg_mean / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

private theorem scaled_distance_inequality {L : Type} [valued_complete_lattice L] (v : theory_with_continuous_lub L) (x₀ x₁ z : step_function_structure_entropy_decomposition_determinant L)
    (m : ℝ≥0) (X c : ℝ) (h_x_nonneg : norm_from_origin x₀.shift_by_neg_mean = X) (hX₁ : norm_from_origin x₁.shift_by_neg_mean = X) (hz : dist z x₀ ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x₁ (v.scale_selection (m • z))) :
    dist (v.scale_selection (m • x₀)) (v.scale_selection (m • x₁)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have hX : 0 ≤ X := h_x_nonneg ▸ norm_nonneg_normed_cone_structure_2 _
  have hm : (0 : ℝ) ≤ m := m.2
  have of_target : dist (v.scale_selection (m • x₀)) (v.scale_selection (m • z)) ≤ 2 * m := by
    refine (v.norm_map_lipschitz_and_bilinear_bounds _ _).1.trans ?_
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    have h : dist x₀.shift_by_neg_mean z.shift_by_neg_mean ≤ 2 :=
      (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance v.sub_unit_has_trivial_valuation x₀ z).trans ((dist_comm x₀ z).le.trans hz)
    nlinarith
  have e₀ : dist (v.scale_selection (m • x₀)) chain_of_boxes.o = m * X := by
    rw [v.norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure, h_x_nonneg]
  have ho : dist (v.scale_selection (m • z)) chain_of_boxes.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.scale_selection (m • z)) (v.scale_selection (m • x₀)) chain_of_boxes.o,
      dist_comm (v.scale_selection (m • z)) (v.scale_selection (m • x₀))]
  have eval_right_branch := (v.parallelogram_and_inner_product_inequality (m • x₁) (m • z)).2 _ (v.norm_map_lipschitz_and_bilinear_bounds (m • z) (m • z)).2.1
  have bs : v.b (m • x₁) (v.scale_selection (m • z)) = m * v.b x₁ (v.scale_selection (m • z)) := by
    simpa [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] using v.b_scalar_linearity m 0 x₁ (v.scale_selection (m • z))
  rw [bs, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure, hX₁] at eval_right_branch
  have sq : dist (v.scale_selection (m • z)) chain_of_boxes.o ^ 2 ≤ (m * (X + 2)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ho 2
  have key : dist (v.scale_selection (m • z)) (v.scale_selection (m • x₁)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb hm]
  linarith [dist_triangle (v.scale_selection (m • x₀)) (v.scale_selection (m • z)) (v.scale_selection (m • x₁))]

theorem prove_p_adic_distance_bound : p_adic_distance_bound := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have adm : ∀ u : ℤ, 0 ≤ u → F.valid_params_structure (u, 1) := fun u hu =>
    ⟨isCoprime_one_right, one_ne_zero, fun v h => by have := hN v; rw [mul_one] at h; omega⟩
  have key_property := key_property_holds F (0, 1) (adm 0 le_rfl)
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.height_basic_properties_hold.local_contribution F.construct_matrix_family_sieve_approximation_bounds_2 (by simpa [int_pair_to_rat_pair] using key_property)
  have h_matrix_eq : F.construct_matrix_family_sieve_approximation_bounds_2.total_rank_sum = k * ρ := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, F.r_formula_explicit_invariants]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.construct_matrix_family_sieve_approximation_bounds_2.z v) = d.D y := fun v => by
      rw [F.translation_eq]; exact d.degree_invariant_under_torsor _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_matrix_eq,
      F.H_eq_via_subtype, translation_data_structure.height_bound_expression_translation_point_helpers]
    push_cast
    ring
  dsimp only
  obtain ⟨degree_ne_infinite, is_step_fn_filtration, -, -⟩ := filter_preserves_height_and_degree_density_approximation_sieve_3 F S (0, 1) hy (adm 0 le_rfl)
  obtain ⟨z, cubic_polynomial_log_height_main_inequality, -, decode_integer_from_nat, pair_to_vector_embedding⟩ := asymptotic_bounds_and_scaling.kernel_eq_image_pi_smul d degree_ne_infinite ((k : ℝ≥0)⁻¹)
  have h_step_filtration_2 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z (ρ + 1) := by
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    have h := pair_to_vector_embedding _ is_step_fn_filtration
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne')
    (by simpa [int_pair_to_rat_pair] using key_property_holds F _ (adm u u.cast_nonneg)) cubic_polynomial_log_height_main_inequality h_step_filtration_2
  have norm_ratio_bound_special := matrix_step_filtration_foundations.norm_ratio_bound_special A.mass F.construct_matrix_family_sieve_approximation_bounds_2.tomatrix_step_function_data_structure hk 1 (by simp) (by simpa [int_pair_to_rat_pair] using key_property) k (by simp)
    (by positivity) z (ρ + 1) h_step_filtration_2
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    neg_zero, NNReal.coe_natCast] at norm_ratio_bound_special
  have short := step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (A.pl ℓ).sub_unit_has_trivial_valuation z ((k : ℝ≥0)⁻¹ • F.extract_z_component (0, 1))
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps] at short
  have e₀ : F.extract_z_component (0, 1) = F.construct_matrix_family_sieve_approximation_bounds_2.support_pair (0, 1) := by
    simp only [translation_data_structure.extract_z_component, int_pair_to_rat_pair, Int.cast_zero, Int.cast_one]
  have e₁ : F.extract_z_component ((u : ℤ), 1) = F.construct_matrix_family_sieve_approximation_bounds_2.support_pair (((u : ℤ) : ℚ), 1) := by
    simp only [translation_data_structure.extract_z_component, int_pair_to_rat_pair, Int.cast_one]
  rw [← e₀] at norm_ratio_bound_special
  set X := norm_from_origin (F.extract_z_component (0, 1)).shift_by_neg_mean with hX
  have h_x_nonneg : 0 ≤ X := norm_nonneg_normed_cone_structure_2 _
  clear_value X
  have hQ : X ^ 2 / k - 2 * X ≤
      (F.construct_matrix_family_sieve_approximation_bounds_2.h A.mass).local_energy_density 1 z (ρ + 1) - z.step_mean * ∑ v, (F.construct_matrix_family_sieve_approximation_bounds_2.z v).step_mean := by
    nlinarith [norm_ratio_bound_special, mul_le_mul_of_nonneg_right (short.trans decode_integer_from_nat) h_x_nonneg]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((X / k) ^ 2 - 2 * (X / k)) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤
      (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.extract_z_component ((u : ℤ), 1)) ((A.pl ℓ).scale_selection (m • z)) := by
    have h := (A.pl ℓ).b_scalar_linearity (k : ℝ≥0)⁻¹ 0 (F.extract_z_component ((u : ℤ), 1)) ((A.pl ℓ).scale_selection (m • z))
    rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e₁]
    rw [← mm] at G
    have hG := (sub_le_sub_right (mul_le_mul_of_nonneg_left hQ m.coe_nonneg)
      (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le))
    field_simp
  have h_shift_eq_x_div_k : norm_from_origin ((k : ℝ≥0)⁻¹ • F.extract_z_component (0, 1)).shift_by_neg_mean = X / k := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure, ← hX, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX₁ : norm_from_origin ((k : ℝ≥0)⁻¹ • F.extract_z_component ((u : ℤ), 1)).shift_by_neg_mean = X / k := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure,
      filtered_height_constant_density_approximation_sieve_3 F _ _ (adm u u.cast_nonneg) (adm 0 le_rfl), ← hX,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (scaled_distance_inequality (A.pl ℓ) _ _ z m _ _ h_shift_eq_x_div_k hX₁ decode_integer_from_nat hb).trans (le_of_eq ?_)
  congr 2
  ring

end multivariate_polynomial_homogeneous.density_approximation_sieve
