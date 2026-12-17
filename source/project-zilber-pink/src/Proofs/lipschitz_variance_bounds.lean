import Proofs.bilinear_form_invariance

open scoped NNReal
open Filter Topology
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

private theorem sup_norm_additivity {L : Type*} [valued_complete_lattice L] (u w : step_function_structure_entropy_decomposition_determinant L) : u.is_rat_of ⊞₂ w.is_rat_of = (u ⊞₂ w).is_rat_of := by
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity,
    step_function_structure_entropy_decomposition_determinant.step_add_compose, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

theorem weighted_variance_bound {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hN : 1 ≤ N) (pow_le_house_pow : c ≤ N * r ^ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ r) (corollary_Q : 0 ≤ b) (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (derivation_valuation_transfer_from_hypotheses : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) : d ^ 2 ≤ 2 * c := by
  have valuation_bound_submodule_2 : 0 < N := by linarith
  have height_of_finite_family_nonneg : 0 ≤ 1 / N := by positivity
  have main_hypothesis_bundle_instance : 1 / N ≤ 1 := by rw [div_le_one valuation_bound_submodule_2]; exact hN
  have hs : 0 ≤ 1 - 1 / N := by linarith
  have h_analytic_4 : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    linarith
  have h_nonneg_expr : 0 ≤ N * r - c / r := by
    rw [sub_nonneg, div_le_iff₀ hr]
    nlinarith
  have local_cont_diff_congruence : (N * r - c / r) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ h_nonneg_expr h_analytic_4 2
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

section theory_with_continuous_lub
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem lipschitz_bound_b_two_variables (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n n' : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : |v.b y n - v.b y n'| ≤ p_adic_norm_formula y.is_rat_of * dist n n' :=
  (v.g_lipschitz_and_bilinear_bound y y).2.2.1.lipschitz_bound_convex_geometry_busemann n n'

theorem translation_distance_bound_group_action_invariance (x Θ : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.nonunit_iff_valuation_lt_one (x ⊞₂ Θ)) (v.nonunit_iff_valuation_lt_one x) ≤ p_adic_norm_formula Θ.is_rat_of := by
  refine ((v.g_lipschitz_and_bilinear_bound _ _).1).trans_eq ?_
  rw [← sup_norm_additivity, dist_comm, dist_op_right]

theorem triangle_inequality_translation (x Θ T : step_function_structure_entropy_decomposition_determinant 𝔏) :
    v.b T (v.nonunit_iff_valuation_lt_one x) + fin_sum_inclusion T.is_rat_of Θ.is_rat_of - p_adic_norm_formula T.is_rat_of * √(2 * (v.b Θ (v.nonunit_iff_valuation_lt_one x) - fin_sum_inclusion x.is_rat_of Θ.is_rat_of)) ≤
      v.b T (v.nonunit_iff_valuation_lt_one (x ⊞₂ Θ)) := by
  set r := p_adic_norm_formula Θ.is_rat_of with h_r_def
  set c := v.b Θ (v.nonunit_iff_valuation_lt_one x) - fin_sum_inclusion x.is_rat_of Θ.is_rat_of
  have hc : 0 ≤ c := by
    have := (v.inner_product_and_distance_inequality Θ x).1
    rw [hermitian_trace_form_symmetric] at this
    linarith
  have valuation_subring_integral : 0 ≤ p_adic_norm_formula T.is_rat_of := dist_nonneg
  have hsq : 0 ≤ p_adic_norm_formula T.is_rat_of * √(2 * c) := mul_nonneg valuation_subring_integral (Real.sqrt_nonneg _)
  have height_zero_one_bound_2 := translation_distance_bound_group_action_invariance v x Θ
  have lipschitz_bound_2 := lipschitz_bound_b_two_variables v T (v.nonunit_iff_valuation_lt_one (x ⊞₂ Θ)) (v.nonunit_iff_valuation_lt_one x)
  have h_inner_bound := inner_le_norm_mul_norm_normed_cone_structure_3 T.is_rat_of Θ.is_rat_of
  rw [← h_r_def] at height_zero_one_bound_2 h_inner_bound
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at height_zero_one_bound_2 h_inner_bound
    have h0 : dist (v.nonunit_iff_valuation_lt_one (x ⊞₂ Θ)) (v.nonunit_iff_valuation_lt_one x) = 0 := le_antisymm height_zero_one_bound_2 dist_nonneg
    rw [h0, mul_zero] at lipschitz_bound_2
    rw [mul_zero] at h_inner_bound
    have := abs_le.1 lipschitz_bound_2
    have := abs_le.1 h_inner_bound
    linarith
  set K := v.b T (v.nonunit_iff_valuation_lt_one x) - fin_sum_inclusion T.is_rat_of x.is_rat_of
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.nonunit_iff_valuation_lt_one x) + fin_sum_inclusion T.is_rat_of Θ.is_rat_of - p_adic_norm_formula T.is_rat_of * √(2 * c) - K / N ≤ v.b T (v.nonunit_iff_valuation_lt_one (x ⊞₂ Θ)) := by
    intro N hN pow_le_house_pow
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by linarith
    set p₀ := v.nonunit_iff_valuation_lt_one x
    set p₁ := v.nonunit_iff_valuation_lt_one (x ⊞₂ Θ)
    set transform_neg_I_smul_composition := v.nonunit_iff_valuation_lt_one (x ⊞₂ (N : ℝ≥0) • Θ)
    have h_shift_commute : (x ⊞₂ (N : ℝ≥0) • Θ).is_rat_of = x.is_rat_of ⊞₂ (N : ℝ≥0) • Θ.is_rat_of := by
      rw [← sup_norm_additivity, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one valuation_bound_submodule_2]; exact hN⟩
    set m := to_transfer_data p₀ transform_neg_I_smul_composition (1 / N)
    have h_dist_bound_8 : dist p₁ transform_neg_I_smul_composition ≤ (N - 1) * r := by
      refine ((v.g_lipschitz_and_bilinear_bound _ _).1).trans ?_
      rw [h_shift_commute, ← sup_norm_additivity]
      refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
      have zero_t : dist Θ.is_rat_of ((N : ℝ≥0) • Θ.is_rat_of) = p_adic_norm_formula Θ.is_rat_of * ((N : ℝ) - 1) := by
        have h := norm_one_scalar_multiple Θ.is_rat_of 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, zero_t, mul_comm]
    have h_inner_product_bound_4 : fin_sum_inclusion Θ.is_rat_of x.is_rat_of + N * r ^ 2 ≤ v.b Θ transform_neg_I_smul_composition := by
      refine le_trans ?_ (v.inner_product_and_distance_inequality Θ _).1
      rw [h_shift_commute]
      refine le_trans ?_ (additive_pairing _ _ _)
      rw [inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, NNReal.coe_natCast]
    have h_radius_ineq : N * r ^ 2 - c ≤ r * dist p₀ transform_neg_I_smul_composition := by
      have := abs_le.1 (lipschitz_bound_b_two_variables v Θ transform_neg_I_smul_composition p₀)
      rw [hermitian_trace_form_symmetric] at h_inner_product_bound_4
      rw [dist_comm]
      linarith
    have cn := convex_combination_distance_bound_convex_geometry_busemann_2 p₀ transform_neg_I_smul_composition p₁ ht
    have hm : dist p₁ m ^ 2 ≤ 2 * c := by
      refine weighted_variance_bound hr hc hN pow_le_house_pow dist_nonneg ?_ dist_nonneg h_dist_bound_8 h_radius_ineq cn
      exact height_zero_one_bound_2
    have hm' : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le hm
    have extended_config_implies_main := v.bilinear_form_is_continuous T p₀ transform_neg_I_smul_composition (1 / N) ht
    have h_degree_le_n : fin_sum_inclusion T.is_rat_of x.is_rat_of + N * fin_sum_inclusion T.is_rat_of Θ.is_rat_of ≤ v.b T transform_neg_I_smul_composition := by
      refine le_trans ?_ (v.inner_product_and_distance_inequality T _).1
      rw [h_shift_commute]
      refine le_trans ?_ (additive_pairing _ _ _)
      rw [inner_smul_right_normed_cone_structure, NNReal.coe_natCast]
    have hlip := abs_le.1 (lipschitz_bound_b_two_variables v T m p₁)
    have h_applied_12 : p_adic_norm_formula T.is_rat_of * dist m p₁ ≤ p_adic_norm_formula T.is_rat_of * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm' valuation_subring_integral
    have h_scaled_bound_5 : 1 / N * (fin_sum_inclusion T.is_rat_of x.is_rat_of + N * fin_sum_inclusion T.is_rat_of Θ.is_rat_of) ≤ 1 / N * v.b T transform_neg_I_smul_composition :=
      mul_le_mul_of_nonneg_left h_degree_le_n ht.1
    have e1 : 1 / N * (fin_sum_inclusion T.is_rat_of x.is_rat_of + N * fin_sum_inclusion T.is_rat_of Θ.is_rat_of) = fin_sum_inclusion T.is_rat_of x.is_rat_of / N + fin_sum_inclusion T.is_rat_of Θ.is_rat_of := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - fin_sum_inclusion T.is_rat_of x.is_rat_of / N := by
      simp only [K]; ring
    rw [e1] at h_scaled_bound_5
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ => v.b T (v.nonunit_iff_valuation_lt_one x) + fin_sum_inclusion T.is_rat_of Θ.is_rat_of - p_adic_norm_formula T.is_rat_of * √(2 * c) - K / N) atTop
      (𝓝 (v.b T (v.nonunit_iff_valuation_lt_one x) + fin_sum_inclusion T.is_rat_of Θ.is_rat_of - p_adic_norm_formula T.is_rat_of * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN => bound N ?_ ?_⟩
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith [le_max_left 1 (c / r ^ 2)]
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans this)
    rwa [div_le_iff₀ (by positivity)] at h

end theory_with_continuous_lub

theorem special_submonoid_exists : h_main_conjunction := fun A q x Θ T => triangle_inequality_translation (A.pl q) x Θ T

end bounded_height_framework.E.global_zeta_properties
