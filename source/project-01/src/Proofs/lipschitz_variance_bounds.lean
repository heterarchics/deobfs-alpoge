import Proofs.bilinear_form_invariance

open scoped NNReal
open Filter Topology
noncomputable section
namespace bounded_height_framework_2.E.compatible_shift_sequences
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

private theorem sup_norm_additivity {L : Type*} [valued_complete_lattice L] (u w : step_function_structure_entropy_decomposition_determinant L) : u.shift_by_neg_mean ⊞₂ w.shift_by_neg_mean = (u ⊞₂ w).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm,
    step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

theorem weighted_variance_bound {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hN : 1 ≤ N) (pow_le_house_pow : c ≤ N * r ^ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ r) (corollary_Q : 0 ≤ b) (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (derivation_valuation_transfer_from_hypotheses : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) : d ^ 2 ≤ 2 * c := by
  have valuation_bound_submodule : 0 < N := by linarith
  have height_of_finite_family_nonneg : 0 ≤ 1 / N := by positivity
  have flat_subproperty_from_valuation_separation : 1 / N ≤ 1 := by rw [div_le_one valuation_bound_submodule]; exact hN
  have hs : 0 ≤ 1 - 1 / N := by linarith
  have h_analytic_7 : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    linarith
  have h_nonneg_expr : 0 ≤ N * r - c / r := by
    rw [sub_nonneg, div_le_iff₀ hr]
    nlinarith
  have local_cont_diff_congruence : (N * r - c / r) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ h_nonneg_expr h_analytic_7 2
  have main_implication_one_holds_number_theoretic_transfer : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have hb2 : b ^ 2 ≤ ((N - 1) * r) ^ 2 := pow_le_pow_left₀ corollary_Q hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2 - 1 / N * (1 - 1 / N) * (N * r - c / r) ^ 2 =
      (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have step : d ^ 2 ≤ (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    rw [← key]
    have h1 := mul_le_mul_of_nonneg_left main_implication_one_holds_number_theoretic_transfer hs
    have h2 := mul_le_mul_of_nonneg_left hb2 height_of_finite_family_nonneg
    have h3 := mul_le_mul_of_nonneg_left local_cont_diff_congruence (mul_nonneg height_of_finite_family_nonneg hs)
    linarith
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

section surjective_valuation_structure
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : surjective_valuation_structure 𝔏)

theorem lipschitz_bound_b (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n n' : v.T.tonorm_structure_entropy_decomposition_determinant.X) : |v.b y n - v.b y n'| ≤ hermitian_norm y.shift_by_neg_mean * dist n n' :=
  (v.norm_map_lipschitz_and_bilinear_bounds y y).2.2.1.busemann_lipschitz_convex_geometry_busemann_2 n n'

theorem translation_distance_bound_group_action_invariance (x Θ : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.nonunit_iff_has_zero (x ⊞₂ Θ)) (v.nonunit_iff_has_zero x) ≤ hermitian_norm Θ.shift_by_neg_mean := by
  refine ((v.norm_map_lipschitz_and_bilinear_bounds _ _).1).trans_eq ?_
  rw [← sup_norm_additivity, dist_comm, dist_self_add_eq_norm]

theorem triangle_inequality_translation (x Θ T : step_function_structure_entropy_decomposition_determinant 𝔏) :
    v.b T (v.nonunit_iff_has_zero x) + inner_product_def T.shift_by_neg_mean Θ.shift_by_neg_mean - hermitian_norm T.shift_by_neg_mean * √(2 * (v.b Θ (v.nonunit_iff_has_zero x) - inner_product_def x.shift_by_neg_mean Θ.shift_by_neg_mean)) ≤
      v.b T (v.nonunit_iff_has_zero (x ⊞₂ Θ)) := by
  set r := hermitian_norm Θ.shift_by_neg_mean with h_r_def
  set c := v.b Θ (v.nonunit_iff_has_zero x) - inner_product_def x.shift_by_neg_mean Θ.shift_by_neg_mean
  have hc : 0 ≤ c := by
    have := (v.parallelogram_and_inner_product_inequality Θ x).1
    rw [dist_symm_normed_cone_structure] at this
    linarith
  have valuation_subring_integral : 0 ≤ hermitian_norm T.shift_by_neg_mean := dist_nonneg
  have hsq : 0 ≤ hermitian_norm T.shift_by_neg_mean * √(2 * c) := mul_nonneg valuation_subring_integral (Real.sqrt_nonneg _)
  have height_zero_one_bound := translation_distance_bound_group_action_invariance v x Θ
  have lipschitz_bound := lipschitz_bound_b v T (v.nonunit_iff_has_zero (x ⊞₂ Θ)) (v.nonunit_iff_has_zero x)
  have h_inner_bound := inner_le_norm_mul_norm_normed_cone_structure_2 T.shift_by_neg_mean Θ.shift_by_neg_mean
  rw [← h_r_def] at height_zero_one_bound h_inner_bound
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at height_zero_one_bound h_inner_bound
    have h0 : dist (v.nonunit_iff_has_zero (x ⊞₂ Θ)) (v.nonunit_iff_has_zero x) = 0 := le_antisymm height_zero_one_bound dist_nonneg
    rw [h0, mul_zero] at lipschitz_bound
    rw [mul_zero] at h_inner_bound
    have := abs_le.1 lipschitz_bound
    have := abs_le.1 h_inner_bound
    linarith
  set K := v.b T (v.nonunit_iff_has_zero x) - inner_product_def T.shift_by_neg_mean x.shift_by_neg_mean
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.nonunit_iff_has_zero x) + inner_product_def T.shift_by_neg_mean Θ.shift_by_neg_mean - hermitian_norm T.shift_by_neg_mean * √(2 * c) - K / N ≤ v.b T (v.nonunit_iff_has_zero (x ⊞₂ Θ)) := by
    intro N hN pow_le_house_pow
    have valuation_bound_submodule : (0 : ℝ) < N := by linarith
    set p₀ := v.nonunit_iff_has_zero x
    set p₁ := v.nonunit_iff_has_zero (x ⊞₂ Θ)
    set transform_neg_I_smul_composition := v.nonunit_iff_has_zero (x ⊞₂ (N : ℝ≥0) • Θ)
    have h_shift_commute : (x ⊞₂ (N : ℝ≥0) • Θ).shift_by_neg_mean = x.shift_by_neg_mean ⊞₂ (N : ℝ≥0) • Θ.shift_by_neg_mean := by
      rw [← sup_norm_additivity, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one valuation_bound_submodule]; exact hN⟩
    set m := holds_commutation_under_algebra_map p₀ transform_neg_I_smul_composition (1 / N)
    have h_dist_bound_6 : dist p₁ transform_neg_I_smul_composition ≤ (N - 1) * r := by
      refine ((v.norm_map_lipschitz_and_bilinear_bounds _ _).1).trans ?_
      rw [h_shift_commute, ← sup_norm_additivity]
      refine (shift_isometry _ _ _ _).trans ?_
      have upper_set : dist Θ.shift_by_neg_mean ((N : ℝ≥0) • Θ.shift_by_neg_mean) = hermitian_norm Θ.shift_by_neg_mean * ((N : ℝ) - 1) := by
        have h := ray_param_by_norm Θ.shift_by_neg_mean 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, upper_set, mul_comm]
    have h_inner_product_bound_3 : inner_product_def Θ.shift_by_neg_mean x.shift_by_neg_mean + N * r ^ 2 ≤ v.b Θ transform_neg_I_smul_composition := by
      refine le_trans ?_ (v.parallelogram_and_inner_product_inequality Θ _).1
      rw [h_shift_commute]
      refine le_trans ?_ (inner_add_le_right _ _ _)
      rw [bregman_smul_right, dist_self_eq_norm_sq, NNReal.coe_natCast]
    have h_radius_ineq : N * r ^ 2 - c ≤ r * dist p₀ transform_neg_I_smul_composition := by
      have := abs_le.1 (lipschitz_bound_b v Θ transform_neg_I_smul_composition p₀)
      rw [dist_symm_normed_cone_structure] at h_inner_product_bound_3
      rw [dist_comm]
      linarith
    have cn := convex_combination_distance_bound_convex_geometry_busemann_2 p₀ transform_neg_I_smul_composition p₁ ht
    have hm : dist p₁ m ^ 2 ≤ 2 * c := by
      refine weighted_variance_bound hr hc hN pow_le_house_pow dist_nonneg ?_ dist_nonneg h_dist_bound_6 h_radius_ineq cn
      exact height_zero_one_bound
    have hm' : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le hm
    have extended_config_implies_main := v.b_is_additive T p₀ transform_neg_I_smul_composition (1 / N) ht
    have h_degree_le_n : inner_product_def T.shift_by_neg_mean x.shift_by_neg_mean + N * inner_product_def T.shift_by_neg_mean Θ.shift_by_neg_mean ≤ v.b T transform_neg_I_smul_composition := by
      refine le_trans ?_ (v.parallelogram_and_inner_product_inequality T _).1
      rw [h_shift_commute]
      refine le_trans ?_ (inner_add_le_right _ _ _)
      rw [bregman_smul_right, NNReal.coe_natCast]
    have hlip := abs_le.1 (lipschitz_bound_b v T m p₁)
    have h_applied_15 : hermitian_norm T.shift_by_neg_mean * dist m p₁ ≤ hermitian_norm T.shift_by_neg_mean * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm' valuation_subring_integral
    have h_scaled_bound_4 : 1 / N * (inner_product_def T.shift_by_neg_mean x.shift_by_neg_mean + N * inner_product_def T.shift_by_neg_mean Θ.shift_by_neg_mean) ≤ 1 / N * v.b T transform_neg_I_smul_composition :=
      mul_le_mul_of_nonneg_left h_degree_le_n ht.1
    have e1 : 1 / N * (inner_product_def T.shift_by_neg_mean x.shift_by_neg_mean + N * inner_product_def T.shift_by_neg_mean Θ.shift_by_neg_mean) = inner_product_def T.shift_by_neg_mean x.shift_by_neg_mean / N + inner_product_def T.shift_by_neg_mean Θ.shift_by_neg_mean := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - inner_product_def T.shift_by_neg_mean x.shift_by_neg_mean / N := by
      simp only [K]; ring
    rw [e1] at h_scaled_bound_4
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ => v.b T (v.nonunit_iff_has_zero x) + inner_product_def T.shift_by_neg_mean Θ.shift_by_neg_mean - hermitian_norm T.shift_by_neg_mean * √(2 * c) - K / N) atTop
      (𝓝 (v.b T (v.nonunit_iff_has_zero x) + inner_product_def T.shift_by_neg_mean Θ.shift_by_neg_mean - hermitian_norm T.shift_by_neg_mean * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN => bound N ?_ ?_⟩
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith [le_max_left 1 (c / r ^ 2)]
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans this)
    rwa [div_le_iff₀ (by positivity)] at h

end surjective_valuation_structure

theorem special_submonoid_exists : ideal_dimension_formula := fun A q x Θ T => triangle_inequality_translation (A.pl q) x Θ T

end bounded_height_framework_2.E.compatible_shift_sequences
