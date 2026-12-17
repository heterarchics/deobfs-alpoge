import Mathlib
import Proofs.mixed_analysis_algebra_assertions
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem algebraic_independence_product_invariance {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : valid_params_probabilistic_independence_bounds (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ dx_ratio_eq_co_ratio θ c₀ 𝒰 T' = dx_ratio_eq_co_ratio θ c₀ 𝒰 T := by
  obtain ⟨s, hs, h⟩ := h
  have h1 : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by
    simp only [h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
  refine ⟨fun h0 => h1 ▸ mul_ne_zero (pow_ne_zero _ hs) h0, funext ?_⟩
  rintro (_ | k)
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [h1, h, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hs]

theorem opaque_proposition_good_uniformization_hypotheses : main_conjunction_of_hypotheses_good_uniformization_hypotheses := by
  intro choice_q_H_pi_bound statement_bounded_integer_lifts_and_rational_submodules h_orbit_axioms main_existence_result_stack_matrix_and_group_action hypothesis_9 prove_group_action_analyticity graded_alg_hom_iterated cl analytic_composition_basic_property G_property_6 max_bound_bounded_arithmetic_instances_3_2 g r M c 𝒯 hG
  classical
  have hB := graded_alg_hom_iterated g r M c 𝒯 hG
  obtain ⟨base_result_concludes_main_package, h_s_c_ne_zero, 𝓗, hH, -, -, h_log_height_bound_2, -⟩ := max_bound_bounded_arithmetic_instances_3_2 g r
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => co M (sym v) k) (evaluation_structure_derivation_wronskian_galois_invariance g r) := fun k => ((hH _).1 (h_log_height_bound_2 M k)).1
  have p_adic_lift_bound : ∀ c₀, ∀ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r, co M (sym v) c₀ ≠ 0 → ∃ f : finset_inr_univ (g + r) → coefficient_sum_type g r M,
      Function.Injective (fderiv ℂ (fun y p => F.proportional_entries_from (co M) c₀ (sym y) (f p)) v) := fun c₀ v boolean_component_weight h0 => by
    have hR : ∀ k, DifferentiableAt ℂ (fun y => F.proportional_entries_from (co M) c₀ (sym y) k) v := fun k =>
      ((hA k v boolean_component_weight).div (hA c₀ v boolean_component_weight) h0).differentiableAt
    obtain ⟨f, hf⟩ := finite_subset_dual_separating
      (fun k => (fderiv ℂ (fun y => F.proportional_entries_from (co M) c₀ (sym y) k) v : upper_triangle_function (g + r) →ₗ[ℂ] ℂ)) fun z hz => by
        refine sym_injective_analytic_parametrization ((hB.derivative_injectivity (sym v) boolean_component_weight (sym z) (fderiv ℂ (fun y => co M (sym y) c₀) v z / co M (sym v) c₀)
          (sym_matrix_is_symmetric z) fun k => ?_).trans antisym_to_sym_linear.map_zero.symm)
        have h1 := directional_deriv_as_complex_deriv (hA k v boolean_component_weight).differentiableAt (sym z)
        have h2 : ∀ t : ℂ, sym (restrict_upper (sym v + t • sym z)) = sym v + t • sym z := fun t =>
          sym_is_symm_inv (by rw [transpose_add, transpose_smul, sym_matrix_is_symmetric, sym_matrix_is_symmetric])
        have h3 : (fun y => co M (sym y) k) =ᶠ[𝓝 v] (fun y => F.proportional_entries_from (co M) c₀ (sym y) k) * fun y => co M (sym y) c₀ :=
          ((hA c₀ v boolean_component_weight).continuousAt.eventually_ne h0).mono fun y hy => (div_mul_cancel₀ _ hy).symm
        simp only [h2, sym_inv_x] at h1
        rw [h1, h3.fderiv_eq, fderiv_mul (hR k) (hA c₀ v boolean_component_weight).differentiableAt]
        have h4 : fderiv ℂ (fun y => F.proportional_entries_from (co M) c₀ (sym y) k) v z = 0 := hz k
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h4]
        unfold F.proportional_entries_from
        ring
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => hR (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z hz => hf z fun p => congrFun hz p
  refine ⟨p_adic_lift_bound, fun 𝒰 h_det_norm_lower_bound c₀ hc₀ => ?_⟩
  set Ω : Set (upper_triangle_function (g + r)) := sym ⁻¹' nonvanishing_product_set (extended_siegel_domain g r) (co M) 𝒰 with sym_implies
  have hπ : AnalyticOnNhd ℂ (fun v => ∏ k ∈ 𝒰, co M (sym v) k) (evaluation_structure_derivation_wronskian_galois_invariance g r) := ((hH _).1 (finset_prod_meromorphic _ fun k => h_log_height_bound_2 M k)).1
  have kernel_nonzero : ∀ v ∈ Ω, co M (sym v) c₀ ≠ 0 := fun v boolean_component_weight => Finset.prod_ne_zero_iff.1 boolean_component_weight.2 _ hc₀
  have hden : ∀ γ ∈ star_preserves_lie_bracket g r M, ∀ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r, (den γ.1 (sym v)).det ≠ 0 := fun γ hγ v boolean_component_weight => by
    obtain ⟨-, γ₀, -, -, h, -⟩ := (statement_bounded_integer_lifts_and_rational_submodules g r).2.2.1 γ ((hB.mem γ).1 hγ).1
    rw [(h_orbit_axioms g r).2.2.1 γ ((hB.mem γ).1 hγ).1, ← h]
    exact (((choice_q_H_pi_bound g).2.1 γ₀).2 _ boolean_component_weight.2).1
  have hst : ∀ γ ∈ star_preserves_lie_bracket g r M, ∀ v ∈ Ω, extend_action γ v ∈ Ω ∧ dx_ratio_eq_co_ratio (co M) c₀ 𝒰 (sym (extend_action γ v)) = dx_ratio_eq_co_ratio (co M) c₀ 𝒰 (sym v) := by
    intro γ hγ v boolean_component_weight
    obtain ⟨h1, h2⟩ := (hB.mem γ).1 hγ
    obtain ⟨h3, h4⟩ := algebraic_independence_product_invariance c₀ 𝒰 (h2 _ boolean_component_weight.1)
    rw [sym_implies, Set.mem_preimage, ((prove_group_action_analyticity _ v).2 γ (hden γ hγ v boolean_component_weight.1)).2.1]
    refine ⟨⟨?_, h3 boolean_component_weight.2⟩, h4⟩
    rw [(choice_q_H_pi_bound _).1]
    exact ((main_existence_result_stack_matrix_and_group_action g r _ boolean_component_weight.1).2.2.2 _ ((statement_bounded_integer_lifts_and_rational_submodules g r).2.2.1 γ h1).1).1
  have h_basis_ext : ∀ T ∈ extended_siegel_domain g r, restrict_upper T ∈ evaluation_structure_derivation_wronskian_galois_invariance g r := fun T h => by show sym _ ∈ extended_siegel_domain g r; rwa [sym_is_symm_inv h.1]
  refine ⟨⟨star_preserves_lie_bracket g r M, Ω, fun v => dx_ratio_eq_co_ratio (co M) c₀ 𝒰 (sym v),
    isOpen_iff_mem_nhds.2 fun v boolean_component_weight => Filter.Eventually.and (base_result_concludes_main_package.mem_nhds boolean_component_weight.1)
      ((hπ v boolean_component_weight.1).continuousAt.eventually_ne boolean_component_weight.2), fun γ hγ v boolean_component_weight => hden γ hγ v boolean_component_weight.1, hst,
    fun v boolean_component_weight => analyticAt_pi_iff.2 ?_, fun v boolean_component_weight => (p_adic_lift_bound c₀ v boolean_component_weight.1 (kernel_nonzero v boolean_component_weight)).elim fun f hf => ⟨fun p => some (f p), hf⟩,
    fun K hK => ?_⟩, ⟨rfl, rfl, rfl⟩, ⟨fun γ hγ => ⟨((hB.mem γ).1 hγ).1, ?_⟩, fun v boolean_component_weight => boolean_component_weight.1, ?_,
      fun v boolean_component_weight v' hv' h => ?_, analytic_composition_basic_property _ _ _ base_result_concludes_main_package h_s_c_ne_zero hπ⟩, fun h_omega_ne_zero => ?_⟩
  · rintro (_ | k)
    exacts [((hA c₀ v boolean_component_weight.1).pow _).div (hπ v boolean_component_weight.1) boolean_component_weight.2, (hA k v boolean_component_weight.1).div (hA c₀ v boolean_component_weight.1) (kernel_nonzero v boolean_component_weight)]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨K', hK1, hK2, h_one_le_pow⟩ := hB.proper {y ∈ closedBall 0 R | 1 ≤ R * ‖∏ k ∈ 𝒰, y k‖}
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_closedBall.isClosed_le (by fun_prop) (by fun_prop))
        fun _ h => h.1) fun y hy => nonvanishing_product_implies h_det_norm_lower_bound fun h0 => by
          have := hy.2
          rw [h0, norm_zero, mul_zero] at this
          exact absurd this (by norm_num)
    have hc : IsCompact (restrict_upper '' K') := hK2.image (continuous_pi fun p => continuous_apply_apply p.1.1 p.1.2)
    have hsub : restrict_upper '' K' ⊆ evaluation_structure_derivation_wronskian_galois_invariance g r := by
      rintro _ ⟨T, hT, rfl⟩
      exact h_basis_ext T (hK1 hT)
    refine ⟨{v ∈ restrict_upper '' K' | ‖co M (sym v)‖ ^ 𝒰.card ≤
      ((2 + R) ^ (𝒰.card + 1)) ^ 𝒰.card * ‖∏ k ∈ 𝒰, co M (sym v) k‖}, fun v boolean_component_weight => ⟨hsub boolean_component_weight.1, fun h0 => ?_⟩,
      hc.of_isClosed_subset (hc.isClosed.isClosed_le
        (((continuousOn_pi.2 fun k => (hA k).continuousOn.mono hsub).norm).pow _)
        (continuousOn_const.mul (hπ.continuousOn.mono hsub).norm)) fun _ h => h.1, fun v boolean_component_weight hx => ?_⟩
    · obtain ⟨j, hj⟩ := (hB.off _ (hsub boolean_component_weight.1)).2 none
      have := boolean_component_weight.2
      rw [h0, norm_zero, mul_zero] at this
      exact absurd this (not_le.2 (pow_pos (norm_pos_iff.2 fun h => hj (congrFun h _)) _))
    · have hle : ∀ j, ‖dx_ratio_eq_co_ratio (co M) c₀ 𝒰 (sym v) j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (hR _ hx)
      obtain ⟨γ, hγ, T, hT, h1⟩ := h_one_le_pow _ boolean_component_weight.1 (co M (sym v) c₀)⁻¹ ⟨by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hR _ hx))]
        exact fun k => (congrArg norm (div_eq_inv_mul _ _)).symm.trans_le (hle (some k)), by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hle none) (norm_nonneg _))
        have h2 := kernel_nonzero v boolean_component_weight
        have h3 := boolean_component_weight.2
        rw [← norm_mul, ← norm_one (α := ℂ)]
        congr 1
        simp only [dx_ratio_eq_co_ratio, Option.elim, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, inv_pow]
        field_simp⟩
      have h2 : extend_action γ⁻¹ v = restrict_upper T := by
        have h3 := (prove_group_action_analyticity _ (restrict_upper T)).2 γ (hden γ hγ _ (h_basis_ext T (hK1 hT)))
        rw [sym_injective_analytic_parametrization (v := v) (h1.trans (by rw [h3.2.1, sym_is_symm_inv (hK1 hT).1])), ← (h3.2.2.2 γ⁻¹).2, inv_mul_cancel,
          (prove_group_action_analyticity _ _).1]
      obtain ⟨h4, h5⟩ := hst γ⁻¹ ((star_preserves_lie_bracket g r M).inv_mem hγ) v boolean_component_weight
      refine ⟨γ⁻¹, (star_preserves_lie_bracket g r M).inv_mem hγ, ⟨T, hT, h2.symm⟩, ?_⟩
      rw [norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => 
        ((height_bound_for_finite_family (X := extended_siegel_domain g r) (θ := co M) (T := sym (extend_action γ⁻¹ v)) hc₀ h4).2 k hk).trans ?_
      rw [h5]
      gcongr
      exact hR _ hx
  · have hd : ((4 : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (hG.compatible_structure_canonical_family.2.1.mul_left 2)
    exact (hB.gamma_component_divisibility γ hγ).1.imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h.2 i j)
  · obtain ⟨C, hC⟩ := hB.grow_function
    refine ⟨C * (((𝒰.card + 1) * 4 ^ g : ℕ) : ℝ), fun v boolean_component_weight i j => ?_⟩
    obtain ⟨-, h2⟩ := height_bound_for_finite_family (X := extended_siegel_domain g r) (θ := co M) (T := sym v) hc₀ boolean_component_weight
    obtain ⟨T, hT, hT'⟩ := h_det_norm_lower_bound.1
    rw [mul_assoc, ← Real.log_pow]
    have valuation_compat : 2 ≤ 2 + ‖dx_ratio_eq_co_ratio (co M) c₀ 𝒰 (sym v)‖ := le_add_of_nonneg_right (norm_nonneg _)
    refine hC _ boolean_component_weight.1 T hT _ (valuation_compat.trans (le_self_pow₀ (by linarith) (by positivity))) ?_ (fun o => ?_) i j
    · rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)
    · obtain ⟨j, hj⟩ := h_det_norm_lower_bound.2 o
      exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
        (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity))
  · obtain ⟨γ, hγ, h1⟩ := hB.sep _ boolean_component_weight.1 _ hv'.1 ⟨co M (sym v') c₀ / co M (sym v) c₀,
      div_ne_zero (kernel_nonzero _ hv') (kernel_nonzero _ boolean_component_weight), funext fun k => by
        have h3 : co M (sym v) k / _ = co M (sym v') k / _ := congrFun h (some k)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, h3, div_mul_cancel₀ _ (kernel_nonzero _ hv')]⟩
    exact ⟨γ, hγ, by rw [extend_action, ← h1, sym_inv_x]⟩
  · obtain ⟨v0, cons_le_sum_pairs : v0 ∈ Ω⟩ := h_omega_ne_zero
    obtain ⟨𝔭, -, h_intro_var_8⟩ := (hypothesis_9 g r).2.1
    obtain ⟨P, hP, one_point_weighted_sum_probabilistic_independence_bounds, hiff⟩ := (G_property_6 _ _ (extended_siegel_domain g r) (co M) 𝒰 _ hc₀).2 (fun x hx0 hrel => by
      have := (cl g r M c 𝒯 hG 𝔭 _ (h_intro_var_8 _ cons_le_sum_pairs.1).1).2.2.2 x (nonvanishing_product_implies h_det_norm_lower_bound hx0)
      rw [(h_intro_var_8 _ cons_le_sum_pairs.1).2.1] at this
      exact this hrel) (extended_siegel_domain g r) ⟨⟨∅, Set.empty_subset _, by simp⟩, ⟨_, cons_le_sum_pairs.1⟩, by
        rintro _ _ ⟨𝒴, h_covariance, rfl⟩ ⟨𝒵, h_closed_interior, rfl⟩ hU
        refine or_iff_not_imp_left.2 fun hn T' hT' => ⟨hT', fun Φ' diagonalize_cover_result => ?_⟩
        obtain ⟨T, hT, hn⟩ := Set.not_subset.1 hn
        obtain ⟨Φ, hΦ, h0⟩ : ∃ Φ ∈ 𝒴, Φ T ≠ 0 := by
          by_contra h
          exact hn ⟨hT, fun Φ hΦ => by_contra fun h1 => h ⟨Φ, hΦ, h1⟩⟩
        have han : ∀ Ψ ∈ F.theta_specialization (co (g := g) (r := r) M), AnalyticOnNhd ℂ (fun v => Ψ (sym v)) (evaluation_structure_derivation_wronskian_galois_invariance g r) := by
          rintro _ ⟨k, Q, -, -, rfl⟩ v boolean_component_weight
          exact AnalyticAt.aeval_mvPolynomial (fun k => hA k v boolean_component_weight) Q
        have := (han Φ' (h_closed_interior diagonalize_cover_result)).eqOn_zero_of_preconnected_of_eventuallyEq_zero h_s_c_ne_zero.isPreconnected (h_basis_ext T hT) (by
          filter_upwards [base_result_concludes_main_package.mem_nhds (h_basis_ext T hT), (han Φ (h_covariance hΦ) _ (h_basis_ext T hT)).continuousAt.eventually_ne
            (by rwa [sym_is_symm_inv hT.1])] with y h1 h2
          exact ((hU h1).resolve_left fun h3 => h2 (h3.2 Φ hΦ)).2 Φ' diagonalize_cover_result) (h_basis_ext T' hT')
        rw [← sym_is_symm_inv hT'.1]
        exact this⟩ ⟨_, cons_le_sum_pairs.1, cons_le_sum_pairs⟩
    refine ⟨P, hP, Set.Subset.antisymm (fun z hz => ?_) ?_⟩
    · obtain ⟨T, hT, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds hz
      exact ⟨restrict_upper T, by show sym _ ∈ nonvanishing_product_set _ _ _; rwa [sym_is_symm_inv hT.1.1], by simp only [sym_is_symm_inv hT.1.1]⟩
    · rintro _ ⟨v, boolean_component_weight, rfl⟩
      exact (hiff _ boolean_component_weight).2 boolean_component_weight.1

end theta_series_lie_algebra.good_uniformization_hypotheses
