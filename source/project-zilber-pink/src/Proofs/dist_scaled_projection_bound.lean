module

public import Proofs.bilinear_lipschitz_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem dist_scaled_projection_bound {x u : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : x.step_mean = 0) (hu : u.step_mean = 0) (hu0 : u ≠ 0)
    (h : codimension_irreducible_component_dimension_3 v u x = 0) {T : ℝ≥0} (valuation_subring_integral : 0 < T) (hT : p_adic_norm_formula x ≤ T * p_adic_norm_formula u) :
    dist x (T • u) ^ 2 - dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (T • u)) ^ 2 ≤ p_adic_norm_formula x ^ 2 := by
  have h_mem_filter : (T • u).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hu, mul_zero]
  have hn : 0 < p_adic_norm_formula u := lt_of_le_of_ne (norm_nonneg_normed_cone_structure_3 u) (fun h0 => hu0 (norm_eq_zero_iff_normed_cone_structure.mp h0.symm))
  have h_t_pos_2 : (0 : ℝ) < T := valuation_subring_integral
  have h_ball_bound_3 : v.b u (v.nonunit_iff_valuation_lt_one (T • u)) = T * p_adic_norm_formula u ^ 2 := by
    have h1 := v.b_scales_linearly T 0 u (v.nonunit_iff_valuation_lt_one (T • u))
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, b_diag_equals_norm_sq v h_mem_filter, norm_smul_nnreal] at h1
    have h2 : (T : ℝ) * v.b u (v.nonunit_iff_valuation_lt_one (T • u)) = (T : ℝ) * (T * p_adic_norm_formula u ^ 2) := by rw [← h1]; ring
    exact mul_left_cancel₀ h_t_pos_2.ne' h2
  have hbx : v.b u (v.nonunit_iff_valuation_lt_one x) = fin_sum_inclusion u x := by unfold codimension_irreducible_component_dimension_3 at h; linarith
  have hl := b_lipschitz_in_n_additive_combinatorics_sieve v hu (v.g_lipschitz_and_bilinear_bound x x).2.1 (v.g_lipschitz_and_bilinear_bound (T • u) (T • u)).2.1
  rw [hbx, h_ball_bound_3] at hl
  have hA := (abs_le.mp hl).1
  have hcs : fin_sum_inclusion u x ≤ p_adic_norm_formula u * p_adic_norm_formula x := le_trans (le_abs_self _) (inner_le_norm_mul_norm_normed_cone_structure_3 u x)
  have hB : 0 ≤ (T : ℝ) * p_adic_norm_formula u ^ 2 - fin_sum_inclusion u x := by nlinarith [norm_nonneg_normed_cone_structure_3 x]
  have hD : dist x (T • u) ^ 2 = p_adic_norm_formula x ^ 2 + (T : ℝ) ^ 2 * p_adic_norm_formula u ^ 2 - 2 * T * fin_sum_inclusion u x := by
    rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric x u]; ring
  have hAB : (T : ℝ) * p_adic_norm_formula u ^ 2 - fin_sum_inclusion u x ≤ p_adic_norm_formula u * dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (T • u)) := by linarith
  have hsq := mul_self_le_mul_self hB hAB
  have key : p_adic_norm_formula u ^ 2 * ((T : ℝ) ^ 2 * p_adic_norm_formula u ^ 2 - 2 * T * fin_sum_inclusion u x) ≤
      p_adic_norm_formula u ^ 2 * dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (T • u)) ^ 2 := by
    nlinarith [sq_nonneg (fin_sum_inclusion u x)]
  have graded_eigenvector_fixed := le_of_mul_le_mul_left key (by positivity)
  rw [hD]
  linarith

theorem dist_scaled_projection_bound_v2 {x u : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : x.step_mean = 0) (hu : u.step_mean = 0) (hu0 : u ≠ 0)
    (h : codimension_irreducible_component_dimension_3 v u x = 0) {T : ℝ} (analytic_approx_3 : 1 ≤ T) (hT : p_adic_norm_formula x ≤ T * p_adic_norm_formula u) :
    dist (v.nonunit_iff_valuation_lt_one (to_transfer_data x (T.toNNReal • u) T⁻¹)) (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) T⁻¹) ^ 2 ≤
      T⁻¹ * p_adic_norm_formula x ^ 2 := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have nilpotent_approx_bound : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T valuation_subring_integral.le
  have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr valuation_subring_integral.le, inv_le_one_of_one_le₀ analytic_approx_3⟩
  have h_mem_filter : (T.toNNReal • u).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hu, mul_zero]
  have hg : (to_transfer_data x (T.toNNReal • u) T⁻¹).step_mean = 0 := by
    rw [geodesic_eq_op _ _ hs, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hx, h_mem_filter]; ring
  have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) (v.nonunit_iff_valuation_lt_one (to_transfer_data x (T.toNNReal • u) T⁻¹)) hs
  have h1 : dist (v.nonunit_iff_valuation_lt_one (to_transfer_data x (T.toNNReal • u) T⁻¹)) (v.nonunit_iff_valuation_lt_one x) ≤ T⁻¹ * dist x (T.toNNReal • u) := by
    have := (v.g_lipschitz_and_bilinear_bound (to_transfer_data x (T.toNNReal • u) T⁻¹) x).1
    rw [zero_component_implies_identity_additive_combinatorics_sieve hg, zero_component_implies_identity_additive_combinatorics_sieve hx, dist_comm (to_transfer_data x (T.toNNReal • u) T⁻¹) x,
      geodesic_distance_property _ _ hs] at this
    exact this
  have h2 : dist (v.nonunit_iff_valuation_lt_one (to_transfer_data x (T.toNNReal • u) T⁻¹)) (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) ≤
      (1 - T⁻¹) * dist x (T.toNNReal • u) := by
    have := (v.g_lipschitz_and_bilinear_bound (to_transfer_data x (T.toNNReal • u) T⁻¹) (T.toNNReal • u)).1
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
  have hx2 : 0 ≤ T⁻¹ * T⁻¹ * p_adic_norm_formula x ^ 2 := by positivity
  nlinarith

theorem dist_proj_add_sub_nonexpanding {p p' u : step_function_structure_entropy_decomposition_determinant 𝔏} (hp : p.step_mean = 0) (hp' : p'.step_mean = 0) (hu : u.step_mean = 0)
    (h : codimension_irreducible_component_dimension_3 v u p = 0) (h' : codimension_irreducible_component_dimension_3 v u p' = 0) :
    dist (v.nonunit_iff_valuation_lt_one (p ⊞₂ u)) (v.nonunit_iff_valuation_lt_one (p' ⊞₂ u)) ≤ dist (v.nonunit_iff_valuation_lt_one p) (v.nonunit_iff_valuation_lt_one p') := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [op_zero_right, op_zero_right]
  have hn : 0 < p_adic_norm_formula u := lt_of_le_of_ne (norm_nonneg_normed_cone_structure_3 u) (fun h0 => hu0 (norm_eq_zero_iff_normed_cone_structure.mp h0.symm))
  have hbound : ∀ {x : step_function_structure_entropy_decomposition_determinant 𝔏}, x.step_mean = 0 → codimension_irreducible_component_dimension_3 v u x = 0 → ∀ T : ℝ, 1 ≤ T → p_adic_norm_formula x ≤ T * p_adic_norm_formula u →
      dist (v.nonunit_iff_valuation_lt_one (x ⊞₂ u)) (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) T⁻¹) ≤ (T⁻¹ + √(T⁻¹)) * p_adic_norm_formula x := by
    intro x hx hd T analytic_approx_3 hT
    have valuation_subring_integral : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr valuation_subring_integral.le, inv_le_one_of_one_le₀ analytic_approx_3⟩
    have H_product_rule : T⁻¹.toNNReal * T.toNNReal = 1 := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ valuation_subring_integral.le, NNReal.coe_one]
      exact inv_mul_cancel₀ valuation_subring_integral.ne'
    have h_sum_bound_20 : to_transfer_data x (T.toNNReal • u) T⁻¹ = (1 - T⁻¹).toNNReal • x ⊞₂ u := by
      rw [geodesic_eq_op _ _ hs, smul_smul, H_product_rule, one_smul]
    have box_extension_bound := dist_scaled_projection_bound_v2 v hx hu hu0 hd analytic_approx_3 hT
    rw [h_sum_bound_20] at box_extension_bound
    have hc : ((1 - T⁻¹).toNNReal • x ⊞₂ u).step_mean = 0 := by
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hx, hu]; ring
    have height_product_bound_height_invariance_and_dependence : (x ⊞₂ u).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx, hu]; ring
    have h1 : dist (v.nonunit_iff_valuation_lt_one (x ⊞₂ u)) (v.nonunit_iff_valuation_lt_one ((1 - T⁻¹).toNNReal • x ⊞₂ u)) ≤ T⁻¹ * p_adic_norm_formula x := by
      have := (v.g_lipschitz_and_bilinear_bound (x ⊞₂ u) ((1 - T⁻¹).toNNReal • x ⊞₂ u)).1
      rw [zero_component_implies_identity_additive_combinatorics_sieve height_product_bound_height_invariance_and_dependence, zero_component_implies_identity_additive_combinatorics_sieve hc] at this
      refine this.trans ((shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      have hr := normed_smul_metric_space.dist_smul_eq (1 : ℝ≥0) (1 - T⁻¹).toNNReal x
      rw [one_smul, NNReal.coe_one, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),
        show (1 : ℝ) - (1 - T⁻¹) = T⁻¹ by ring, abs_of_nonneg hs.1] at hr
      rw [hr]
      exact le_rfl
    have h2 : dist (v.nonunit_iff_valuation_lt_one ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) T⁻¹) ≤
        √(T⁻¹) * p_adic_norm_formula x := by
      have := Real.sqrt_le_sqrt box_extension_bound
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_mul hs.1, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 x)] at this
    calc dist (v.nonunit_iff_valuation_lt_one (x ⊞₂ u)) (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) T⁻¹)
        ≤ dist (v.nonunit_iff_valuation_lt_one (x ⊞₂ u)) (v.nonunit_iff_valuation_lt_one ((1 - T⁻¹).toNNReal • x ⊞₂ u)) +
          dist (v.nonunit_iff_valuation_lt_one ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) T⁻¹) :=
          dist_triangle _ _ _
      _ ≤ T⁻¹ * p_adic_norm_formula x + √(T⁻¹) * p_adic_norm_formula x := add_le_add h1 h2
      _ = (T⁻¹ + √(T⁻¹)) * p_adic_norm_formula x := by ring
  have log_bound_2 : ∀ T : ℝ, max 1 (max (p_adic_norm_formula p / p_adic_norm_formula u) (p_adic_norm_formula p' / p_adic_norm_formula u)) ≤ T →
      dist (v.nonunit_iff_valuation_lt_one (p ⊞₂ u)) (v.nonunit_iff_valuation_lt_one (p' ⊞₂ u)) ≤
        dist (v.nonunit_iff_valuation_lt_one p) (v.nonunit_iff_valuation_lt_one p') + (T⁻¹ + √(T⁻¹)) * (p_adic_norm_formula p + p_adic_norm_formula p') := by
    intro T hT
    have analytic_approx_3 : 1 ≤ T := le_trans (le_max_left _ _) hT
    have valuation_subring_integral : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr valuation_subring_integral.le, inv_le_one_of_one_le₀ analytic_approx_3⟩
    have h_cd_positive : p_adic_norm_formula p ≤ T * p_adic_norm_formula u := by
      have : p_adic_norm_formula p / p_adic_norm_formula u ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have h_t_le_p_sq : p_adic_norm_formula p' ≤ T * p_adic_norm_formula u := by
      have : p_adic_norm_formula p' / p_adic_norm_formula u ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have bound_iterated := hbound hp h T analytic_approx_3 h_cd_positive
    have k_leq_R_bound := hbound hp' h' T analytic_approx_3 h_t_le_p_sq
    have card_le_two_pow_T := geodesic_convexity_inequality_convex_geometry_busemann_2 (v.nonunit_iff_valuation_lt_one p) (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) (v.nonunit_iff_valuation_lt_one p') (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) hs
    rw [dist_self, mul_zero, add_zero] at card_le_two_pow_T
    have moller_character_formula := dist_nonneg (x := v.nonunit_iff_valuation_lt_one p) (y := v.nonunit_iff_valuation_lt_one p')
    have theorem_aux := mul_nonneg hs.1 moller_character_formula
    calc dist (v.nonunit_iff_valuation_lt_one (p ⊞₂ u)) (v.nonunit_iff_valuation_lt_one (p' ⊞₂ u))
        ≤ dist (v.nonunit_iff_valuation_lt_one (p ⊞₂ u)) (to_transfer_data (v.nonunit_iff_valuation_lt_one p) (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) T⁻¹) +
          dist (to_transfer_data (v.nonunit_iff_valuation_lt_one p) (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) T⁻¹) (to_transfer_data (v.nonunit_iff_valuation_lt_one p') (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) T⁻¹) +
          dist (to_transfer_data (v.nonunit_iff_valuation_lt_one p') (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) T⁻¹) (v.nonunit_iff_valuation_lt_one (p' ⊞₂ u)) := dist_triangle4 _ _ _ _
      _ ≤ (T⁻¹ + √(T⁻¹)) * p_adic_norm_formula p + (1 - T⁻¹) * dist (v.nonunit_iff_valuation_lt_one p) (v.nonunit_iff_valuation_lt_one p') +
          (T⁻¹ + √(T⁻¹)) * p_adic_norm_formula p' := by
          rw [dist_comm (to_transfer_data (v.nonunit_iff_valuation_lt_one p') (v.nonunit_iff_valuation_lt_one (T.toNNReal • u)) T⁻¹) (v.nonunit_iff_valuation_lt_one (p' ⊞₂ u))]
          exact add_le_add (add_le_add bound_iterated card_le_two_pow_T) k_leq_R_bound
      _ ≤ dist (v.nonunit_iff_valuation_lt_one p) (v.nonunit_iff_valuation_lt_one p') + (T⁻¹ + √(T⁻¹)) * (p_adic_norm_formula p + p_adic_norm_formula p') := by nlinarith
  have hlim : Tendsto (fun T : ℝ => dist (v.nonunit_iff_valuation_lt_one p) (v.nonunit_iff_valuation_lt_one p') + (T⁻¹ + √(T⁻¹)) * (p_adic_norm_formula p + p_adic_norm_formula p')) atTop
      (𝓝 (dist (v.nonunit_iff_valuation_lt_one p) (v.nonunit_iff_valuation_lt_one p'))) := by
    have h1 : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun T : ℝ => √(T⁻¹)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa [Function.comp_def, Real.sqrt_zero] using this
    have := ((h1.add h2).mul_const (p_adic_norm_formula p + p_adic_norm_formula p')).const_add (dist (v.nonunit_iff_valuation_lt_one p) (v.nonunit_iff_valuation_lt_one p'))
    simpa using this
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨_, log_bound_2⟩)

end additive_combinatorics_sieve
