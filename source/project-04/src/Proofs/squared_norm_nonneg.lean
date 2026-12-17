import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

theorem nonneg_of_some_function_main_implication_framework {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem main_multi_implication_prop_result : multi_implication_prop := by
  classical
  intro full_closure_structure_instance step_matrix_sub base_implies_target density conjunction_2 extension_prop_2 h_intro_step
  obtain ⟨c0, hc0⟩ := h_intro_step
  intro n
  refine ⟨c0, ?_⟩
  intro X _ U a ι _ g c m hU hΔ hg hc hm f hf
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨C, cone_satisfaction, hp, hbase, non_splitting_chain, top_val_eq⟩ := conjunction_2 (n + 1) X U hU
  have stalk_ring_hom_condition_implies_extension := full_closure_structure_instance.germ (n + 1) U.Ω C cone_satisfaction
  have hdom : ∀ x : U.Ω, x ∈ C.base_preimage := by
    intro x
    show C.p x ∈ C.base
    rw [hbase, hp]
    exact hU.2.1 x x.2
  have hcont : ∀ h : U.Ω → ℂ, C.holomorphic_on_chart h → Continuous h := by
    intro h hh
    have h1 := (stalk_ring_hom_condition_implies_extension.smooth ℂ h (stalk_ring_hom_condition_implies_extension.V_smoothness_transfer h hh).1).1
    have h2 : C.base_preimage = Set.univ := Set.eq_univ_of_forall hdom
    rw [h2] at h1
    exact continuousOn_univ.1 h1
  have zero_character_bounded_denominator : ∀ x : X, 0 ≤ le_sq_bound g x := fun x => nonneg_of_some_function_main_implication_framework _
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let φ : ℕ → U.Ω → ℝ := fun k x =>
    c * Real.log (((k : ℝ) + 1)⁻¹ + le_sq_bound g (x : X)) + ((m : ℝ) - 1) * C.α x
  set M : NNReal := ((U.slice a).top_val fun x => ‖f x‖ₑ ^ 2 * (U.slice a).integrand g c m x).toNNReal
    with hM
  have h_subharmonic_2 : ∀ k, C.smooth_nonneg_potential (φ k) := by
    intro k
    have hδ : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have main : ∀ x ∈ C.base_preimage, ∃ ψ : main_multivariable_approximation.complex_vector_main_multivariable_approximation (n + 1) → ℝ,
        (φ k ∘ C.sec x =ᶠ[nhds (C.p x)] ψ) ∧
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (C.p x) ∧ ∀ v, 0 ≤ main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation ψ (C.p x) v := by
      intro x hx
      let G : main_multivariable_approximation.complex_vector_main_multivariable_approximation (n + 1) → ι → ℂ := fun z i => g i (C.sec x z : X)
      have hG : ∀ i, AnalyticAt ℂ (fun z => G z i) (C.p x) := fun i =>
        (stalk_ring_hom_condition_implies_extension.V_smoothness_transfer (fun y : U.Ω => g i y) ((non_splitting_chain (g i)).1 (hg i))).2.1 x hx
      have L1 := (base_implies_target (n + 1) (C.p x) _ hδ).1 ι G hG
      have L2 := (base_implies_target (n + 1) (C.p x) 1 one_pos).1 (Fin (n + 1)) (fun z => z)
        (fun i =>
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt _)
      refine ⟨fun z => c * Real.log (((k : ℝ) + 1)⁻¹ + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (G z)) +
          ((m : ℝ) - 1) * Real.log (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (fun i => z i)), ?_, ?_, ?_⟩
      · filter_upwards [stalk_ring_hom_condition_implies_extension.sec_vanishing x hx] with ξ hξ
        simp only [Function.comp_apply, φ, measurable_fibration_structure.α, hξ.2.1]
        try rfl
      · exact (contDiffAt_const.mul L1.1).add (contDiffAt_const.mul L2.1)
      · intro v
        have h1 : ContDiffAt ℝ 2
            (fun z => Real.log (((k : ℝ) + 1)⁻¹ + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (G z))) (C.p x) :=
          L1.1.of_le (by simp)
        have h2 : ContDiffAt ℝ 2 (fun z : main_multivariable_approximation.complex_vector_main_multivariable_approximation (n + 1) =>
            Real.log (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (fun i => z i))) (C.p x) :=
          L2.1.of_le (by simp)
        have e1 := (full_closure_structure_instance.second.cont_diff_product (n + 1) _ _ c (C.p x) v h1 h1).2.2.1
        have e2 := (full_closure_structure_instance.second.cont_diff_product (n + 1) _ _ ((m : ℝ) - 1) (C.p x) v h2 h2).2.2.1
        have eval_rename_sum_inr_eq_aeval_map := (full_closure_structure_instance.second.cont_diff_product (n + 1) _ _ 0 (C.p x) v
          ((contDiffAt_const (c := c)).mul h1)
          ((contDiffAt_const (c := (m : ℝ) - 1)).mul h2)).1
        beta_reduce at e1 e2 eval_rename_sum_inr_eq_aeval_map
        rw [eval_rename_sum_inr_eq_aeval_map, e1, e2]
        exact add_nonneg (mul_nonneg hc (L1.2 v)) (mul_nonneg hm1 (L2.2 v))
    refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
    · obtain ⟨ψ, he, hψ, -⟩ := main x hx
      exact hψ.congr_of_eventuallyEq he
    · obtain ⟨ψ, he, -, hl⟩ := main x hx
      show 0 ≤ main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation (φ k ∘ C.sec x) (C.p x) v
      rw [(full_closure_structure_instance.second.deriv_prop (n + 1) _ _ (C.p x) v).2 he]
      exact hl v
  have hanti : Antitone φ := by
    intro k l exists_compatible_beta x
    simp only [φ]
    have := zero_character_bounded_denominator (x : X)
    gcongr
  have h_approx_cond_2 : C.is_complex_differentiable_at a fun x => f x := (extension_prop_2 n X U C a hp).1 f hf.1
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ k, C.fiber_sum_integral a (wt (fun x => f x) (φ k + C.α)) ≤ M := by
    intro k
    refine le_trans ((extension_prop_2 n X U C a hp).2 _ (fun x => ‖f x‖ₑ ^ 2 * (U.slice a).integrand g c m x)
      fun x => ?_) (le_of_eq (ENNReal.coe_toNNReal (ne_of_lt hf.2.2)).symm)
    have ht : (0 : ℝ) < 1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (C.p x) := by
      have := nonneg_of_some_function_main_implication_framework (C.p x); linarith
    have hd := density (f x) (le_sq_bound g (x : X)) c (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (C.p x)) m (zero_character_bounded_denominator x) hc ht
    calc wt (fun y : U.Ω => f y) (φ k + C.α) x
        = ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + le_sq_bound g (x : X)) +
            m * Real.log (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (C.p x))))) := by
          simp only [wt, φ, Pi.add_apply, measurable_fibration_structure.α]
          congr 3
          ring_nf
      _ ≤ _ := le_iSup (fun k : ℕ => ENNReal.ofReal (‖f x‖ ^ 2 *
            Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + le_sq_bound g (x : X)) +
              m * Real.log (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (C.p x)))))) k
      _ = _ := hd
      _ ≤ _ := by
          simp only [structure_with_polynomial_data.integrand, structure_with_polynomial_data.slice]
          rw [← hp x]
          have h1 := (step_matrix_sub n a).1 (C.p x)
          have h2 := nonneg_of_some_function_main_implication_framework (Fin.tail (C.p x) : main_multivariable_approximation.complex_vector_main_multivariable_approximation n)
          have h3 : main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (Fin.tail (C.p x) : main_multivariable_approximation.complex_vector_main_multivariable_approximation n) ≤
              main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (C.p x) := by
            rw [h1.2.2.2]; nlinarith [norm_nonneg (C.p x 0)]
          gcongr
  obtain ⟨F', h_f_exists_4, h_lintegral_eq, h_measurable_fn⟩ :=
    hc0 n U.Ω C a U.Δ φ (fun x => f x) M cone_satisfaction hbase h_subharmonic_2 hanti h_approx_cond_2 aeval_homogeneous_scaling_span_integrality_transcendence
  let F : X → ℂ := fun x => if h : x ∈ U.Ω then F' ⟨x, h⟩ else 0
  have h_nonzero_6 : (fun x : U.Ω => F x) = F' := by
    funext x
    simp [F, x.2]
  have fderiv_continuous := hcont F' h_f_exists_4
  have alg_elem_in_bot_over_alg_closed : ∀ i, Continuous fun x : U.Ω => g i x := fun i => hcont _ ((non_splitting_chain (g i)).1 (hg i))
  have hqc : Continuous fun x : U.Ω => le_sq_bound g (x : X) := by
    simp only [le_sq_bound, main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation]
    exact continuous_finsetSum _ fun i _ => ((alg_elem_in_bot_over_alg_closed i).norm.pow 2)
  have hpc : Continuous fun x : U.Ω => U.p x := by
    have : (fun x : U.Ω => U.p x) = C.p := funext fun x => (hp x).symm
    rw [this]
    exact cone_satisfaction.cont
  have key : ∀ x : U.Ω, ⨆ k, wt F' (φ k + 2 • C.α) x = ‖F x‖ₑ ^ 2 * U.integrand g c (m + 1) x := by
    intro x
    have ht : (0 : ℝ) < 1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (C.p x) := by
      have := nonneg_of_some_function_main_implication_framework (C.p x); linarith
    have hd := density (F' x) (le_sq_bound g (x : X)) c (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (C.p x)) (m + 1) (zero_character_bounded_denominator x) hc ht
    have h_main_bound_has_sum : F x = F' x := congrFun h_nonzero_6 x
    rw [h_main_bound_has_sum]
    simp only [structure_with_polynomial_data.integrand]
    rw [← hp x, ← hd]
    have exp_nilpotent_intertiner : ∀ k : ℕ, (φ k + 2 • C.α) x = c * Real.log (((k : ℝ) + 1)⁻¹ + le_sq_bound g (x : X)) +
        ((m + 1 : ℕ) : ℝ) * Real.log (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (C.p x)) := by
      intro k
      simp only [φ, Pi.add_apply, Pi.smul_apply]
      simp only [measurable_fibration_structure.α, nsmul_eq_mul]
      push_cast
      ring
    simp only [wt, exp_nilpotent_intertiner]
  have hmeas : Measurable fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.integrand g c (m + 1) x := by
    rw [show (fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.integrand g c (m + 1) x) =
      fun x : U.Ω => ‖F' x‖ₑ ^ 2 * U.integrand g c (m + 1) x from
        funext fun x => by rw [← congrFun h_nonzero_6 x]]
    simp only [structure_with_polynomial_data.integrand]
    have h1 : Measurable fun x : U.Ω => ENNReal.ofReal (le_sq_bound g (x : X)) ^ (-c) :=
      (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp hqc)).measurable
    have h2 : Measurable fun x : U.Ω =>
        ENNReal.ofReal ((1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (m + 1))⁻¹ := by
      apply ENNReal.measurable_ofReal.comp
      apply Measurable.inv
      apply Continuous.measurable
      simp only [main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation]
      fun_prop
    exact (fderiv_continuous.measurable.enorm.pow_const 2).mul (h1.mul h2)
  have hbound : U.top_val (fun x => ‖F x‖ₑ ^ 2 * U.integrand g c (m + 1) x) ≤
      c0 * ENNReal.ofReal (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a) *
        (U.slice a).top_val fun x => ‖f x‖ₑ ^ 2 * (U.slice a).integrand g c m x := by
    rw [top_val_eq _ hmeas, ← ENNReal.coe_toNNReal (ne_of_lt hf.2.2), ← hM]
    calc ∫⁻ x, ‖F x‖ₑ ^ 2 * U.integrand g c (m + 1) x ∂C.μ
        = ∫⁻ x, ⨆ k, wt F' (φ k + 2 • C.α) x ∂C.μ :=
          MeasureTheory.lintegral_congr fun x => (key x).symm
      _ ≤ _ := h_measurable_fn
  refine ⟨F, ⟨(non_splitting_chain F).2 (by rw [h_nonzero_6]; exact h_f_exists_4), fun x hx => by simp [F, hx],
    lt_of_le_of_lt hbound
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) hf.2.2)⟩,
    fun x hx => ?_, hbound⟩
  obtain ⟨h_sub_eq, hx0⟩ := hx
  have := h_lintegral_eq ⟨x, h_sub_eq⟩ (hdom _) (by
    rw [hp]
    simp only [cross_rel]
    exact sub_eq_zero.mpr hx0)
  simp [F, h_sub_eq]
  exact this

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
