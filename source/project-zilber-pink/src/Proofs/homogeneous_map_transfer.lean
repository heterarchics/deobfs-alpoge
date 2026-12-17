import Proofs.homogeneous_poly_substitution

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.matrix_product_vector
open MvPolynomial Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
theorem homogeneous_map_transfer_property_unconditional : homogeneous_map_transfer_property := fun N κ μ _ _ Ω θ k a₀ op analytic li kappa_injective h inv_apply_2 => ⟨lift_preserves_property_probabilistic_independence_bounds kappa_injective h inv_apply_2, fun a g v m q₀ r => by
  have cn := (subst_image_commutes g.hom kappa_injective Ω θ).symm.trans g.im
  obtain ⟨v₀, m₀, r₀⟩ := cn.le ⟨v, m, r⟩
  obtain ⟨Ψ, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ : ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧ (∀ᶠ q in 𝓝 q₀, (q ∈ differential_matrix_data Ω fun v => cauchy_approximation a₀ (θ v)) →
      valid_params_probabilistic_independence_bounds (cauchy_approximation a₀ (θ (Ψ q))) q) ∧ ∀ᶠ z in 𝓝 (v₀, q₀), valid_params_probabilistic_independence_bounds (cauchy_approximation a₀ (θ z.1)) z.2 → Ψ z.2 = z.1 := by
    obtain ⟨t, -, P, -, b, c⟩ := inv' inv_apply_2 m₀
    obtain ⟨Ψ, a1, a2, a3⟩ := li v₀ m₀ _ ((c v₀ m₀ q₀ r₀).2 (b _ r₀))
    have t1 := (analytic_at_eval_mvpoly P q₀).continuousAt.tendsto
    have ne := (AnalyticOnNhd.eval_mvPolynomial (P t) q₀ trivial).continuousAt.eventually_ne (b _ r₀)
    have t2 : Tendsto Prod.fst (𝓝 (v₀, q₀)) (𝓝 v₀) := continuousAt_fst
    have sum_bounded_by_next_growth : Tendsto Prod.snd (𝓝 (v₀, q₀)) (𝓝 q₀) := continuousAt_snd
    refine ⟨Ψ ∘ cauchy_approximation P, a1.comp (analytic_at_eval_mvpoly P q₀), ?_, ?_⟩
    · filter_upwards [t1.eventually a2, ne] with q h1 h2 ⟨y, one_le_y_x, r⟩
      have := (c y one_le_y_x q r).2 h2
      exact scaled_y0 (subst_preserves_relation h (scaled_y0 (h1 ⟨y, one_le_y_x, this⟩) (embed_to_r_vector this))) r
    · filter_upwards [(t2.prodMk_nhds (t1.comp sum_bounded_by_next_growth)).eventually a3, sum_bounded_by_next_growth.eventually ne, t2.eventually (op.mem_nhds m₀)] with z h1 h2 h3 r
      exact h1 ((c _ h3 _ r).2 h2)
  obtain ⟨s, s0, rfl⟩ := r
  have f1 : AnalyticAt ℂ (fun u => s • cauchy_approximation a (θ u)) v := ((analytic_at_eval_mvpoly a _).comp (analytic v m)).fun_const_smul
  have e0 : Ψ (s • cauchy_approximation a (θ v)) = v₀ := card_le_two_pow_T.self_of_nhds r₀
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = fun u => Ψ (s • cauchy_approximation a (θ u)) := ⟨_, rfl⟩
  have f2 : AnalyticAt ℂ Φ v := hΦ ▸ bound_iterated.comp_of_eq' f1 rfl
  have e1 : Φ v = v₀ := hΦ ▸ e0
  have matrix_right_inverse : ∀ᶠ u in 𝓝 v, valid_params_probabilistic_independence_bounds (cauchy_approximation a₀ (θ (Φ u))) (cauchy_approximation a (θ u)) := by
    filter_upwards [f1.continuousAt.tendsto.eventually k_leq_R_bound, op.mem_nhds m] with u h1 h2
    exact hΦ ▸ scaled_y0 (h1 (cn.le ⟨u, h2, s, s0, rfl⟩)) (embed_to_r_vector ⟨s, s0, rfl⟩)
  obtain ⟨J, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := analytic_local_inverse_homogeneous_map_transfer_and_scaling f2 fun w w_is_grade_zero => by
    obtain ⟨l, rfl, d⟩ := row_update_single v w
    have drop_prefix_x := d.continuousAt.tendsto
    have d1 := (analytic _ m).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d
    generalize fderiv ℂ θ (l 0) w = w' at d1
    have d2 := ((analytic_at_eval_mvpoly a₀ _).comp (analytic _ m₀)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (f2.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d) e1.symm
    rw [w_is_grade_zero, map_zero] at d2
    obtain ⟨c, c0, e2⟩ := matrix_right_inverse.self_of_nhds
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (inv_apply_2 _ m₀).1
    have g_inverse_lipschitz := fun i => zero_linear_map (((computable_snd_snd_triple d1 (a i)).fun_mul (hasDerivAt_pi.1 d2 j)).fun_sub ((computable_snd_snd_triple d1 (a j)).fun_mul (hasDerivAt_pi.1 d2 i)))
      ((drop_prefix_x.eventually matrix_right_inverse).mono fun t ⟨s, _, e⟩ => by
        show cauchy_approximation a (θ (l t)) i * cauchy_approximation a₀ (θ (Φ (l t))) j - cauchy_approximation a (θ (l t)) j * cauchy_approximation a₀ (θ (Φ (l t))) i = 0
        rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
    simp only [Function.comp_apply, Pi.zero_apply, mul_zero, add_zero, e1, sub_eq_zero] at g_inverse_lipschitz e2 hj
    obtain ⟨b, hb⟩ : ∃ b : ℂ, b * k * (c * cauchy_approximation a₀ (θ v₀) j) = ∑ i, eval (θ (l 0)) (pderiv i (a j)) * w' i :=
      ⟨_, by rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.2 kappa_injective.ne') (mul_ne_zero c0 hj))]⟩
    obtain ⟨γ, g_at_base, g1, g2⟩ : ∃ γ : ℂ → κ → ℂ, γ 0 = θ (l 0) ∧ HasDerivAt γ (w' - b • θ (l 0)) 0 ∧ ∀ᶠ t in 𝓝 0, valid_params_probabilistic_independence_bounds (θ (l t)) (γ t) := by
      have d3 := ((hasDerivAt_id (0 : ℂ)).const_mul b).const_sub 1
      exact ⟨fun t => (1 - b * t) • θ (l t), by simp, (d3.fun_smul d1).congr_deriv (by simp [sub_eq_add_neg]),
        (d3.continuousAt.eventually_ne (by simp)).mono fun t n => ⟨_, n, rfl⟩⟩
    rw [g.derivative_injectivity _ ⟨_, m, 1, one_ne_zero, (one_smul _ _).symm⟩ (w' - b • θ (l 0)) (fun G u => (by
      have := zero_linear_map (computable_snd_snd_triple g1 G) ((g2.and (drop_prefix_x.eventually (op.mem_nhds m))).mono fun t n => u _ ⟨_, n.2, n.1⟩)
      rwa [g_at_base] at this)) fun i => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, euler_operator (g.hom i)]
        refine sub_eq_zero.2 (mul_right_cancel₀ hj ?_)
        rw [g_inverse_lipschitz, ← hb, show eval (θ (l 0)) (a i) = c * cauchy_approximation a₀ (θ v₀) i from congrFun e2 i]; ring] at g1
    obtain ⟨Θ, a1, -, a3⟩ := li _ m _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    have D4_vec_mul_injective := a1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 g1 g_at_base.symm
    rw [map_zero] at D4_vec_mul_injective
    exact d.unique (D4_vec_mul_injective.congr_of_eventuallyEq ((((drop_prefix_x.prodMk_nhds (g_at_base ▸ g1.continuousAt.tendsto)).eventually a3).and g2).mono
      fun t n => (n.1 n.2).symm))
  have eventually_property_c_at_top : J v₀ = v := e1 ▸ delta_eq_difference.self_of_nhds
  rw [e1] at delta_x_expansion_sum h_main_implication
  have t1 : Tendsto Ψ (𝓝 (s • cauchy_approximation a (θ v))) (𝓝 v₀) := e0 ▸ bound_iterated.continuousAt.tendsto
  have t2 : Tendsto J (𝓝 v₀) (𝓝 v) := eventually_property_c_at_top ▸ delta_x_expansion_sum.continuousAt.tendsto
  have sum_bounded_by_next_growth : Tendsto Prod.fst (𝓝 (v, s • cauchy_approximation a (θ v))) (𝓝 v) := continuousAt_fst
  have opaque_implication_3 : Tendsto Φ (𝓝 v) (𝓝 v₀) := e1 ▸ f2.continuousAt.tendsto
  refine ⟨J ∘ Ψ, delta_x_expansion_sum.comp_of_eq bound_iterated e0, ?_, ?_⟩
  · filter_upwards [k_leq_R_bound, t1.eventually h_main_implication, (t2.comp t1).eventually matrix_right_inverse] with q h1 h2 h3 u
    rw [Function.comp_apply, h2] at h3
    exact scaled_y0 (embed_to_r_vector h3) (h1 (cn.le u))
  · filter_upwards [((opaque_implication_3.comp sum_bounded_by_next_growth).prodMk_nhds continuousAt_snd).eventually card_le_two_pow_T, sum_bounded_by_next_growth.eventually matrix_right_inverse, sum_bounded_by_next_growth.eventually delta_eq_difference] with z h1 h2 h3 u
    exact (congrArg J (h1 (scaled_y0 h2 u))).trans h3⟩

end fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.matrix_product_vector
