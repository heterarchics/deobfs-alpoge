module

public import Proofs.bilinear_form_lipschitz_bounds

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem dist_scaled_projection_bound {x u : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : x.step_mean = 0) (hu : u.step_mean = 0) (hu0 : u ≠ 0)
    (h : negative_inner_sum v u x = 0) {T : ℝ≥0} (valuation_subring_integral : 0 < T) (hT : norm_from_origin x ≤ T * norm_from_origin u) :
    dist x (T • u) ^ 2 - dist (v.base_point x) (v.base_point (T • u)) ^ 2 ≤ norm_from_origin x ^ 2 := by
  have h_mem_filter : (T • u).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hu, mul_zero]
  have hn : 0 < norm_from_origin u := lt_of_le_of_ne (norm_nonneg_normed_cone_structure_3 u) (fun h0 => hu0 (norm_eq_zero_iff_normed_cone_structure.mp h0.symm))
  have h_t_pos_2 : (0 : ℝ) < T := valuation_subring_integral
  have h_ball_bound_3 : v.b u (v.base_point (T • u)) = T * norm_from_origin u ^ 2 := by
    have h1 := v.b_scales_linearly T 0 u (v.base_point (T • u))
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, b_diag_equals_norm_sq v h_mem_filter, norm_smul_nnreal] at h1
    have h2 : (T : ℝ) * v.b u (v.base_point (T • u)) = (T : ℝ) * (T * norm_from_origin u ^ 2) := by rw [← h1]; ring
    exact mul_left_cancel₀ h_t_pos_2.ne' h2
  have hbx : v.b u (v.base_point x) = inner_product_form u x := by unfold negative_inner_sum at h; linarith
  have hl := b_lipschitz_in_n_additive_combinatorics_sieve v hu (v.g_lipschitz_and_bilinear_bound x x).2.1 (v.g_lipschitz_and_bilinear_bound (T • u) (T • u)).2.1
  rw [hbx, h_ball_bound_3] at hl
  have hA := (abs_le.mp hl).1
  have hcs : inner_product_form u x ≤ norm_from_origin u * norm_from_origin x := le_trans (le_abs_self _) (inner_le_norm_mul_norm_normed_cone_structure_3 u x)
  have hB : 0 ≤ (T : ℝ) * norm_from_origin u ^ 2 - inner_product_form u x := by nlinarith [norm_nonneg_normed_cone_structure_3 x]
  have hD : dist x (T • u) ^ 2 = norm_from_origin x ^ 2 + (T : ℝ) ^ 2 * norm_from_origin u ^ 2 - 2 * T * inner_product_form u x := by
    rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure x u]; ring
  have hAB : (T : ℝ) * norm_from_origin u ^ 2 - inner_product_form u x ≤ norm_from_origin u * dist (v.base_point x) (v.base_point (T • u)) := by linarith
  have hsq := mul_self_le_mul_self hB hAB
  have key : norm_from_origin u ^ 2 * ((T : ℝ) ^ 2 * norm_from_origin u ^ 2 - 2 * T * inner_product_form u x) ≤
      norm_from_origin u ^ 2 * dist (v.base_point x) (v.base_point (T • u)) ^ 2 := by
    nlinarith [sq_nonneg (inner_product_form u x)]
  have graded_eigenvector_fixed := le_of_mul_le_mul_left key (by positivity)
  rw [hD]
  linarith

theorem dist_scaled_projection_bound_v2 {x u : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : x.step_mean = 0) (hu : u.step_mean = 0) (hu0 : u ≠ 0)
    (h : negative_inner_sum v u x = 0) {T : ℝ} (analytic_approx : 1 ≤ T) (hT : norm_from_origin x ≤ T * norm_from_origin u) :
    dist (v.base_point (convex_comb_preserved x (T.toNNReal • u) T⁻¹)) (convex_comb_preserved (v.base_point x) (v.base_point (T.toNNReal • u)) T⁻¹) ^ 2 ≤
      T⁻¹ * norm_from_origin x ^ 2 := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have nilpotent_approx_bound : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T valuation_subring_integral.le
  have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr valuation_subring_integral.le, inv_le_one_of_one_le₀ analytic_approx⟩
  have h_mem_filter : (T.toNNReal • u).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hu, mul_zero]
  have hg : (convex_comb_preserved x (T.toNNReal • u) T⁻¹).step_mean = 0 := by
    rw [geodesic_eq_op _ _ hs, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hx, h_mem_filter]; ring
  have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 (v.base_point x) (v.base_point (T.toNNReal • u)) (v.base_point (convex_comb_preserved x (T.toNNReal • u) T⁻¹)) hs
  have h1 : dist (v.base_point (convex_comb_preserved x (T.toNNReal • u) T⁻¹)) (v.base_point x) ≤ T⁻¹ * dist x (T.toNNReal • u) := by
    have := (v.g_lipschitz_and_bilinear_bound (convex_comb_preserved x (T.toNNReal • u) T⁻¹) x).1
    rw [zero_component_implies_identity_additive_combinatorics_sieve hg, zero_component_implies_identity_additive_combinatorics_sieve hx, dist_comm (convex_comb_preserved x (T.toNNReal • u) T⁻¹) x,
      geodesic_distance_property _ _ hs] at this
    exact this
  have h2 : dist (v.base_point (convex_comb_preserved x (T.toNNReal • u) T⁻¹)) (v.base_point (T.toNNReal • u)) ≤
      (1 - T⁻¹) * dist x (T.toNNReal • u) := by
    have := (v.g_lipschitz_and_bilinear_bound (convex_comb_preserved x (T.toNNReal • u) T⁻¹) (T.toNNReal • u)).1
    rw [zero_component_implies_identity_additive_combinatorics_sieve hg, zero_component_implies_identity_additive_combinatorics_sieve h_mem_filter, geodesic_dist_to_endpoint _ _ hs] at this
    exact this
  have sieve_nonzero_cond := dist_scaled_projection_bound v hx hu hu0 h (T := T.toNNReal) (Real.toNNReal_pos.mpr valuation_subring_integral)
    (by rw [nilpotent_approx_bound]; exact hT)
  have main_implication_one_holds_number_theoretic_transfer := mul_self_le_mul_self dist_nonneg h1
  have norm_inv_two_complex_le_one := mul_self_le_mul_self dist_nonneg h2
  have hs1 : 0 ≤ 1 - T⁻¹ := sub_nonneg.mpr hs.2
  have hss : 0 ≤ T⁻¹ * (1 - T⁻¹) := mul_nonneg hs.1 hs1
  have h_min_gap := mul_le_mul_of_nonneg_left sieve_nonzero_cond hss
  have hA := mul_le_mul_of_nonneg_left main_implication_one_holds_number_theoretic_transfer hs1
  have hC := mul_le_mul_of_nonneg_left norm_inv_two_complex_le_one hs.1
  have hx2 : 0 ≤ T⁻¹ * T⁻¹ * norm_from_origin x ^ 2 := by positivity
  nlinarith

theorem dist_proj_add_sub_nonexpanding {p p' u : step_function_structure_entropy_decomposition_determinant 𝔏} (hp : p.step_mean = 0) (hp' : p'.step_mean = 0) (hu : u.step_mean = 0)
    (h : negative_inner_sum v u p = 0) (h' : negative_inner_sum v u p' = 0) :
    dist (v.base_point (p ⊞₂ u)) (v.base_point (p' ⊞₂ u)) ≤ dist (v.base_point p) (v.base_point p') := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [op_zero_right, op_zero_right]
  have hn : 0 < norm_from_origin u := lt_of_le_of_ne (norm_nonneg_normed_cone_structure_3 u) (fun h0 => hu0 (norm_eq_zero_iff_normed_cone_structure.mp h0.symm))
  have hbound : ∀ {x : step_function_structure_entropy_decomposition_determinant 𝔏}, x.step_mean = 0 → negative_inner_sum v u x = 0 → ∀ T : ℝ, 1 ≤ T → norm_from_origin x ≤ T * norm_from_origin u →
      dist (v.base_point (x ⊞₂ u)) (convex_comb_preserved (v.base_point x) (v.base_point (T.toNNReal • u)) T⁻¹) ≤ (T⁻¹ + √(T⁻¹)) * norm_from_origin x := by
    intro x hx hd T analytic_approx hT
    have valuation_subring_integral : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr valuation_subring_integral.le, inv_le_one_of_one_le₀ analytic_approx⟩
    have H_product_rule : T⁻¹.toNNReal * T.toNNReal = 1 := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ valuation_subring_integral.le, NNReal.coe_one]
      exact inv_mul_cancel₀ valuation_subring_integral.ne'
    have h_sum_bound_22 : convex_comb_preserved x (T.toNNReal • u) T⁻¹ = (1 - T⁻¹).toNNReal • x ⊞₂ u := by
      rw [geodesic_eq_op _ _ hs, smul_smul, H_product_rule, one_smul]
    have box_extension_bound := dist_scaled_projection_bound_v2 v hx hu hu0 hd analytic_approx hT
    rw [h_sum_bound_22] at box_extension_bound
    have hc : ((1 - T⁻¹).toNNReal • x ⊞₂ u).step_mean = 0 := by
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hx, hu]; ring
    have height_product_bound_height_invariance_and_dependence : (x ⊞₂ u).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx, hu]; ring
    have h1 : dist (v.base_point (x ⊞₂ u)) (v.base_point ((1 - T⁻¹).toNNReal • x ⊞₂ u)) ≤ T⁻¹ * norm_from_origin x := by
      have := (v.g_lipschitz_and_bilinear_bound (x ⊞₂ u) ((1 - T⁻¹).toNNReal • x ⊞₂ u)).1
      rw [zero_component_implies_identity_additive_combinatorics_sieve height_product_bound_height_invariance_and_dependence, zero_component_implies_identity_additive_combinatorics_sieve hc] at this
      refine this.trans ((op_lipschitz _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      have hr := normed_smul_metric_space.dist_smul_eq (1 : ℝ≥0) (1 - T⁻¹).toNNReal x
      rw [one_smul, NNReal.coe_one, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),
        show (1 : ℝ) - (1 - T⁻¹) = T⁻¹ by ring, abs_of_nonneg hs.1] at hr
      rw [hr]
      exact le_rfl
    have h2 : dist (v.base_point ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (convex_comb_preserved (v.base_point x) (v.base_point (T.toNNReal • u)) T⁻¹) ≤
        √(T⁻¹) * norm_from_origin x := by
      have := Real.sqrt_le_sqrt box_extension_bound
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_mul hs.1, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 x)] at this
    calc dist (v.base_point (x ⊞₂ u)) (convex_comb_preserved (v.base_point x) (v.base_point (T.toNNReal • u)) T⁻¹)
        ≤ dist (v.base_point (x ⊞₂ u)) (v.base_point ((1 - T⁻¹).toNNReal • x ⊞₂ u)) +
          dist (v.base_point ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (convex_comb_preserved (v.base_point x) (v.base_point (T.toNNReal • u)) T⁻¹) :=
          dist_triangle _ _ _
      _ ≤ T⁻¹ * norm_from_origin x + √(T⁻¹) * norm_from_origin x := add_le_add h1 h2
      _ = (T⁻¹ + √(T⁻¹)) * norm_from_origin x := by ring
  have log_bound_8 : ∀ T : ℝ, max 1 (max (norm_from_origin p / norm_from_origin u) (norm_from_origin p' / norm_from_origin u)) ≤ T →
      dist (v.base_point (p ⊞₂ u)) (v.base_point (p' ⊞₂ u)) ≤
        dist (v.base_point p) (v.base_point p') + (T⁻¹ + √(T⁻¹)) * (norm_from_origin p + norm_from_origin p') := by
    intro T hT
    have analytic_approx : 1 ≤ T := le_trans (le_max_left _ _) hT
    have valuation_subring_integral : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr valuation_subring_integral.le, inv_le_one_of_one_le₀ analytic_approx⟩
    have h_cd_positive : norm_from_origin p ≤ T * norm_from_origin u := by
      have : norm_from_origin p / norm_from_origin u ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have h_t_le_p_sq : norm_from_origin p' ≤ T * norm_from_origin u := by
      have : norm_from_origin p' / norm_from_origin u ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have choice_2_aI1_n1_le_k0_2T := hbound hp h T analytic_approx h_cd_positive
    have choice_a_n1_bound := hbound hp' h' T analytic_approx h_t_le_p_sq
    have card_le_two_pow_T := geodesic_convexity_inequality_convex_geometry_busemann_2 (v.base_point p) (v.base_point (T.toNNReal • u)) (v.base_point p') (v.base_point (T.toNNReal • u)) hs
    rw [dist_self, mul_zero, add_zero] at card_le_two_pow_T
    have moller_character_formula := dist_nonneg (x := v.base_point p) (y := v.base_point p')
    have theorem_aux := mul_nonneg hs.1 moller_character_formula
    calc dist (v.base_point (p ⊞₂ u)) (v.base_point (p' ⊞₂ u))
        ≤ dist (v.base_point (p ⊞₂ u)) (convex_comb_preserved (v.base_point p) (v.base_point (T.toNNReal • u)) T⁻¹) +
          dist (convex_comb_preserved (v.base_point p) (v.base_point (T.toNNReal • u)) T⁻¹) (convex_comb_preserved (v.base_point p') (v.base_point (T.toNNReal • u)) T⁻¹) +
          dist (convex_comb_preserved (v.base_point p') (v.base_point (T.toNNReal • u)) T⁻¹) (v.base_point (p' ⊞₂ u)) := dist_triangle4 _ _ _ _
      _ ≤ (T⁻¹ + √(T⁻¹)) * norm_from_origin p + (1 - T⁻¹) * dist (v.base_point p) (v.base_point p') +
          (T⁻¹ + √(T⁻¹)) * norm_from_origin p' := by
          rw [dist_comm (convex_comb_preserved (v.base_point p') (v.base_point (T.toNNReal • u)) T⁻¹) (v.base_point (p' ⊞₂ u))]
          exact add_le_add (add_le_add choice_2_aI1_n1_le_k0_2T card_le_two_pow_T) choice_a_n1_bound
      _ ≤ dist (v.base_point p) (v.base_point p') + (T⁻¹ + √(T⁻¹)) * (norm_from_origin p + norm_from_origin p') := by nlinarith
  have hlim : Tendsto (fun T : ℝ => dist (v.base_point p) (v.base_point p') + (T⁻¹ + √(T⁻¹)) * (norm_from_origin p + norm_from_origin p')) atTop
      (𝓝 (dist (v.base_point p) (v.base_point p'))) := by
    have h1 : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun T : ℝ => √(T⁻¹)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa [Function.comp_def, Real.sqrt_zero] using this
    have := ((h1.add h2).mul_const (norm_from_origin p + norm_from_origin p')).const_add (dist (v.base_point p) (v.base_point p'))
    simpa using this
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨_, log_bound_8⟩)

end additive_combinatorics_sieve
