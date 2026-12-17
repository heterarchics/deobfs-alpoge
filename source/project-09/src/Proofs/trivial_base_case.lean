import Proofs.viscosity_solution_equiv
import Proofs.circle_average_derivative
import Proofs.dot_product_analyticity
import Proofs.quadratic_form_continuity
import Proofs.circle_average_fubini
import Proofs.circle_average_integrable

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_estimates

namespace bounded_height_framework.main_multivariable_approximation


theorem trivial_base_case_proposition : circle_average_estimates := by
  intro hG bound_result orbit_separation h_norm_bound_4 h_module_ext N n C δ φ ρ T hφ hρ η hη
  obtain ⟨ρ₁, h_psi_prop_4, scaled_transcendence, hfr⟩ := dot_product_cone_analyticity.local_analytic_cone_factorization orbit_separation h_module_ext C.toCone ρ T hρ
  obtain ⟨s₀, hs₀, group_convolution_form⟩ := quadratic_form_homogeneity_continuity.cone_approximation_bound_quadratic_form_homogeneity_continuity h_norm_bound_4 C δ φ ρ T hφ hρ η hη
  have h_final_bound_3 := (h_norm_bound_4 N n C δ φ hφ).2.2.2
  have h_inner_inequality := (h_norm_bound_4 N n C δ φ hφ).2.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min h_psi_prop_4 hs₀)] with s hs
  intro X B L V Y hX hV hY
  obtain ⟨F, hF⟩ := hfr X B L V Y hX hV hY
  have hs0 : 0 < s := hs.1
  have h_s_lt_rho : s < ρ₁ := hs.2.trans_le (min_le_left _ _)
  have h_s_le_s0 : s < s₀ := hs.2.trans_le (min_le_right _ _)
  obtain ⟨W, R, -, h_evals_vanish⟩ := hY.2
  have h_w_exists : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) :=
    fun t ht z hz => (hY.1 t (ball_subset_ball scaled_transcendence ht) z hz).1
  have log_height_nonneg_2 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = X 0 := fun t ht => (h_evals_vanish t (ball_subset_ball scaled_transcendence ht)).2.2.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₁ := mem_ball_self h_psi_prop_4
  have hYX : ∀ z ∈ closedBall (0 : ℂ) 1, Y 0 z = X z := fun z hz => by
    simpa using (h_evals_vanish 0 (ball_subset_ball scaled_transcendence h0)).2.1 z hz
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → ℝ, P = fun t z => weighted_log_potential δ φ (Y t z) (F t z) := ⟨_, rfl⟩
  have hchar : ∀ t ∈ ball (0 : ℂ) ρ₁, C.weighted_log_integral δ φ (Y t) =
      Real.circleAverage (P t) 0 1 - weighted_log_potential δ φ (X 0) (F 0 0) := by
    intro t ht
    subst hP
    rw [h_final_bound_3 (Y t) (F t) (fun z hz => (h_w_exists t ht z hz).comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).2), log_height_nonneg_2 t ht, (hF t ht).2]
  have h_weighted_log_eq : C.weighted_log_integral δ φ X = Real.circleAverage (P 0) 0 1 - weighted_log_potential δ φ (X 0) (F 0 0) := by
    subst hP
    rw [h_final_bound_3 X (F 0) hX.2.1.1 (fun z hz => ((hF 0 h0).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => by rw [← hYX z hz]; exact ((hF 0 h0).1 z hz).2)]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [hYX z (sphere_subset_closedBall hz)]
  have h_ball_sphere_product : ∀ p ∈ closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1, p.1 ∈ ball (0 : ℂ) ρ₁ ∧ p.2 ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨closedBall_subset_ball h_s_lt_rho hp.1, sphere_subset_closedBall hp.2⟩
  have hPc : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1) := by
    subst hP
    exact quadratic_form_homogeneity_continuity.cone_function_continuous_on_set bound_result C.toCone δ φ hφ _ Y F
      (fun p hp => (h_w_exists p.1 (h_ball_sphere_product p hp).1 p.2 (h_ball_sphere_product p hp).2).continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (h_ball_sphere_product p hp).1).1 p.2 (h_ball_sphere_product p hp).2).1.continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (h_ball_sphere_product p hp).1).1 p.2 (h_ball_sphere_product p hp).2).2)
  have habs : |s| = s := abs_of_pos hs0
  have h_continuous_9 : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (sphere (0 : ℂ) |s| ×ˢ sphere (0 : ℂ) 1) :=
    hPc.mono (prod_mono (by rw [habs]; exact sphere_subset_closedBall) le_rfl)
  obtain ⟨hint, hswap⟩ := circle_average_fubini_2.circle_average_fubini P s h_continuous_9
  have circle_integrable := circle_average_integrability.circle_integrable_from_continuous_on P s h_continuous_9
  have continuous_on_sphere : ContinuousOn (P 0) (sphere (0 : ℂ) 1) :=
    hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨mem_closedBall_self hs0.le, hz⟩)
  have h_cone_continuous := quadratic_form_homogeneity_continuity.cone_function_continuous_on_sphere h_norm_bound_4 C δ φ T hφ X B L V hX hV
  have hK : EqOn (fun t => C.weighted_log_integral δ φ (Y t))
      (fun t => Real.circleAverage (P t) 0 1 - weighted_log_potential δ φ (X 0) (F 0 0)) (sphere (0 : ℂ) |s|) := by
    intro t ht
    rw [habs] at ht
    exact hchar t (sphere_subset_ball h_s_lt_rho ht)
  have all_integral : CircleIntegrable (fun t => Real.circleAverage (P t) 0 1 - weighted_log_potential δ φ (X 0) (F 0 0)) 0 s :=
    hint.sub (circleIntegrable_const _ _ _)
  refine ⟨(circleIntegrable_congr hK).2 all_integral, ?_⟩
  have existence_special_eigenvector : ∀ z ∈ sphere (0 : ℂ) |1|, Real.circleAverage (fun t => P t z) 0 s ≤
      P 0 z + s ^ 2 * (C.submodule_x δ φ (X z) (V z) + η) := by
    intro z hz
    subst hP
    rw [abs_one] at hz
    have coeff_complex_height_bound : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hmem : ∀ u ∈ closedBall (0 : ℂ) 1, (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁ := by
      intro u hu
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
      rw [mem_closedBall_zero_iff] at hu
      nlinarith
    have hopen : IsOpen {u : ℂ | (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁} :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have h_linear_map_2 : ∀ u : ℂ, AnalyticAt ℂ (fun u : ℂ => ((s : ℂ) * u, z)) u := fun u => by fun_prop
    have h_det_is_unit : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => Y ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) (h_w_exists _ (hmem u hu) z coeff_complex_height_bound) (h_linear_map_2 u)
    have h_im_pos_2 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => F ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => F p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) ((hF _ (hmem u hu)).1 z coeff_complex_height_bound).1 (h_linear_map_2 u)
    have h_eventually_near : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ᶠ v in 𝓝 u,
        C.matrix_submodule_retraction (Y ((s : ℂ) * v) z) (F ((s : ℂ) * v) z) := fun u hu =>
      Filter.eventually_of_mem (hopen.mem_nhds (hmem u hu)) fun v boolean_component_weight => ((hF _ boolean_component_weight).1 z coeff_complex_height_bound).2
    have left_kernel_of_one_minus_eps := circle_average_bound_3.circle_average_bound_2 hG (fun u => weighted_log_potential δ φ (Y ((s : ℂ) * u) z) (F ((s : ℂ) * u) z)) (s ^ 2 * (C.submodule_x δ φ (X z) (V z) + η))
      (fun u hu => (h_inner_inequality _ _ u (h_det_is_unit u hu) (h_im_pos_2 u hu) (h_eventually_near u hu)).1) (by
        intro u hu
        have hu' : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
        rw [(h_inner_inequality _ _ u (h_det_is_unit u hu') (h_im_pos_2 u hu') (h_eventually_near u hu')).2]
        have hd : deriv (fun u => Y ((s : ℂ) * u) z) u = (s : ℂ) • deriv (fun t => Y t z) ((s : ℂ) * u) :=
          deriv_comp_mul_left (f := fun t => Y t z) (c := (s : ℂ)) (x := u)
        rw [hd, Complex.coe_smul, quadratic_form_homogeneity_continuity.cone_function_scalar_homogeneity]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        apply group_convolution_form X B L V Y hX hV hY _ _ z hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
        rw [mem_ball_zero_iff] at hu
        nlinarith)
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    simp only [mul_zero, add_zero] at left_kernel_of_one_minus_eps ⊢
    linarith
  have circle_integrable_3 : CircleIntegrable (fun z => P 0 z + s ^ 2 * (C.submodule_x δ φ (X z) (V z) + η)) 0 1 :=
    (continuous_on_sphere.add (continuousOn_const.mul (h_cone_continuous.add continuousOn_const))).circleIntegrable zero_le_one
  have hmono := Real.circleAverage_mono circle_integrable circle_integrable_3 existence_special_eigenvector
  have hsplit : Real.circleAverage (fun z => P 0 z + s ^ 2 * (C.submodule_x δ φ (X z) (V z) + η)) 0 1 =
      Real.circleAverage (P 0) 0 1 + s ^ 2 * (Real.circleAverage (fun z => C.submodule_x δ φ (X z) (V z)) 0 1 + η) := by
    have hf1 : CircleIntegrable (P 0) 0 1 := continuous_on_sphere.circleIntegrable zero_le_one
    have hf2 : CircleIntegrable (fun z => C.submodule_x δ φ (X z) (V z)) 0 1 := h_cone_continuous.circleIntegrable zero_le_one
    rw [Real.circleAverage_fun_add (f₂ := fun z => s ^ 2 * (C.submodule_x δ φ (X z) (V z) + η)) hf1
      ((continuousOn_const.mul (h_cone_continuous.add continuousOn_const)).circleIntegrable zero_le_one)]
    congr 1
    have e : (fun z => s ^ 2 * (C.submodule_x δ φ (X z) (V z) + η)) = fun z => s ^ 2 • (C.submodule_x δ φ (X z) (V z) + η) := rfl
    rw [e, Real.circleAverage_fun_smul, Real.circleAverage_fun_add hf2 (circleIntegrable_const η 0 1),
      Real.circleAverage_const, smul_eq_mul]
  rw [Real.circleAverage_congr_sphere hK, Real.circleAverage_fun_sub hint (circleIntegrable_const _ _ _),
    Real.circleAverage_const, hswap, h_weighted_log_eq]
  linarith

end bounded_height_framework.main_multivariable_approximation
