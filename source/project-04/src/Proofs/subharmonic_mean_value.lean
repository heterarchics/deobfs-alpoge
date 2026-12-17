import Proofs.subharmonic_viscosity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.subharmonic_mean_value_property

private theorem second_order_taylor_upper_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : E → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (y : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ u : E, ‖u‖ ≤ ρ → ψ (y + u) ≤ ψ y + fderiv ℝ ψ y u +
      fderiv ℝ (fderiv ℝ ψ) y u u / 2 + ε * ‖u‖ ^ 2 / 2 := by
  set B := fderiv ℝ (fderiv ℝ ψ) y
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have hdiff : Differentiable ℝ (fderiv ℝ ψ) := h1.differentiable (by norm_num)
  have hcont : Continuous (fderiv ℝ (fderiv ℝ ψ)) := h1.continuous_fderiv (by norm_num)
  have h_diff_on_ball_3 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  obtain ⟨δ, hδ, h_coefficient⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := y)) ε hε
  refine ⟨δ / 2, by positivity, fun u hu => ?_⟩
  set G : E → E →L[ℝ] ℝ := fun z => fderiv ℝ ψ z - B (z - y)
  have hG : ∀ z ∈ closedBall y (δ / 2), HasFDerivWithinAt G (fderiv ℝ (fderiv ℝ ψ) z - B)
      (closedBall y (δ / 2)) z := by
    intro z _
    have h2 : HasFDerivAt (fun z => B (z - y)) B z := by
      exact (B.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)).congr_fderiv (by ext; simp)
    exact ((hdiff z).hasFDerivAt.sub h2).hasFDerivWithinAt
  have approx_comap_prop : ∀ z ∈ closedBall y (δ / 2), ‖fderiv ℝ (fderiv ℝ ψ) z - B‖ ≤ ε := by
    intro z hz
    have : dist z y < δ := lt_of_le_of_lt (mem_closedBall.1 hz) (by linarith)
    exact le_of_lt (by simpa [dist_eq_norm] using h_coefficient this)
  set c := B u u + ε * ‖u‖ ^ 2
  set h : ℝ → ℝ := fun t => ψ (y + t • u) - t * fderiv ℝ ψ y u - t ^ 2 / 2 * c
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, y + t • u ∈ closedBall y (δ / 2) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    nlinarith [norm_nonneg u, ht.2]
  have hderiv : ∀ t : ℝ, HasDerivAt h (fderiv ℝ ψ (y + t • u) u - fderiv ℝ ψ y u - t * c) t := by
    intro t
    have hp : HasDerivAt (fun t : ℝ => y + t • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add y
    have hq := ((h_diff_on_ball_3 (y + t • u)).hasFDerivAt.comp_hasDerivAt t hp)
    have hl : HasDerivAt (fun t : ℝ => t * fderiv ℝ ψ y u) (fderiv ℝ ψ y u) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ ψ y u)
    have hs : HasDerivAt (fun t : ℝ => t ^ 2 / 2 * c) (t * c) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).mul_const c
      convert this using 1; ring
    exact (hq.sub hl).sub hs
  have hanti : AntitoneOn h (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have alg_hom_result := (convex_closedBall y (δ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le hG approx_comap_prop
      (mem_closedBall_self (by positivity)) (hmem t ht')
    have h_g_exists_2 : G y = fderiv ℝ ψ y := by simp [G]
    rw [h_g_exists_2, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1] at alg_hom_result
    have v_le_bound_expr : G (y + t • u) u - fderiv ℝ ψ y u ≤ ε * (t * ‖u‖) * ‖u‖ := by
      have := (G (y + t • u) - fderiv ℝ ψ y).le_opNorm u
      rw [sub_apply] at this
      calc _ ≤ |G (y + t • u) u - fderiv ℝ ψ y u| := le_abs_self _
        _ ≤ _ := this.trans (mul_le_mul_of_nonneg_right alg_hom_result (norm_nonneg u))
    have const_fn_bound : G (y + t • u) u = fderiv ℝ ψ (y + t • u) u - t * B u u := by
      simp [G, add_sub_cancel_left, map_smul]
    rw [const_fn_bound] at v_le_bound_expr
    have : fderiv ℝ ψ (y + t • u) u - fderiv ℝ ψ y u - t * c ≤ 0 := by
      simp only [c]; nlinarith
    exact this
  have height_zero_one_bound := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [h, zero_smul, add_zero, zero_mul, sub_zero, one_smul, one_mul, one_pow] at height_zero_one_bound
  simp only [c] at height_zero_one_bound
  linarith

private theorem circle_average_quadratic_form (a p q α β γ : ℝ) :
    Real.circleAverage (fun ζ : ℂ => a + ζ.re * p + ζ.im * q +
      (ζ.re ^ 2 * α + ζ.re * ζ.im * β + ζ.im ^ 2 * γ)) 0 1 = a + (α + γ) / 2 := by
  have hasFDeriv_re_of_hasDerivAt : ∀ θ : ℝ, (circleMap 0 1 θ).re = Real.cos θ := fun θ => by
    simp [circleMap, Complex.exp_ofReal_mul_I_re]
  have hasFDeriv_im_of_hasDerivAt : ∀ θ : ℝ, (circleMap 0 1 θ).im = Real.sin θ := fun θ => by
    simp [circleMap, Complex.exp_ofReal_mul_I_im]
  rw [Real.circleAverage_def]
  simp only [hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt, smul_eq_mul]
  have hd : ∀ θ ∈ uIcc 0 (2 * Real.pi), HasDerivAt (fun θ => a * θ + p * Real.sin θ - q * Real.cos θ +
      α * (θ / 2 + Real.sin θ * Real.cos θ / 2) + β * (Real.sin θ ^ 2 / 2) +
      γ * (θ / 2 - Real.sin θ * Real.cos θ / 2))
      (a + Real.cos θ * p + Real.sin θ * q + (Real.cos θ ^ 2 * α +
        Real.cos θ * Real.sin θ * β + Real.sin θ ^ 2 * γ)) θ := by
    intro θ _
    have fiber_product_construction := hasDerivAt_id θ
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have eval2_homogeneous_scaling_compatible_embedding_lifting := hs.mul hc
    have pfaffian_as_determinant_of_submatrix := hs.pow 2
    have := (((((fiber_product_construction.const_mul a).add (hs.const_mul p)).sub (hc.const_mul q)).add
      (((fiber_product_construction.div_const 2).add (eval2_homogeneous_scaling_compatible_embedding_lifting.div_const 2)).const_mul α)).add
      ((pfaffian_as_determinant_of_submatrix.div_const 2).const_mul β)).add (((fiber_product_construction.div_const 2).sub (eval2_homogeneous_scaling_compatible_embedding_lifting.div_const 2)).const_mul γ)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    linear_combination (-(α + γ) / 2) * Real.sin_sq_add_cos_sq θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
  field_simp
  ring

section height_bound_ackermann_19_transcendence_schanuel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
private theorem usc_within_at_to_at {f : E → ℝ} {s : Set E} {x : E}
    (h : UpperSemicontinuousWithinAt f s x) (hs : s ∈ 𝓝 x) : UpperSemicontinuousAt f x := by
  intro c hc
  have := h c hc
  rwa [nhdsWithin_eq_nhds.2 hs] at this

private theorem complex_smul_decomposition_subharmonic_mean_value_property (ζ : ℂ) (x : E) :
    ζ • x = ζ.re • x + ζ.im • (I • x) := by
  conv_lhs => rw [← Complex.re_add_im ζ]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

private theorem second_derivative_nonneg_at_max {Ω : Set E} {w : E → ℝ} (sym_implies : IsOpen Ω) (hw : subharmonic_on_domain Ω w)
    {y : E} (hy : y ∈ Ω) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (w - ψ) y) (v : E) :
    0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation ψ y v := by
  by_contra hneg
  rw [not_le] at hneg
  set L := complex_hessian_quadratic_form_main_multivariable_approximation ψ y v
  set B := fderiv ℝ (fderiv ℝ ψ) y
  set D := fderiv ℝ ψ y
  have fatou_component : v ≠ 0 := by
    rintro rfl
    simp [L, complex_hessian_quadratic_form_main_multivariable_approximation] at hneg
  have v_none_eq_x : 0 < ‖v‖ := norm_pos_iff.2 fatou_component
  set ε := -L / ‖v‖ ^ 2 with set_eps
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨ρ, hρ, hT⟩ := second_order_taylor_upper_bound (hψ.of_le (by norm_num)) y hε
  obtain ⟨b, hb⟩ := hw.1.2 y hy
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hmax.and hb).and (sym_implies.mem_nhds hy))
  set t := min ρ (δ / 2) with ht
  have h_t_pos : 0 < t := lt_min hρ (by positivity)
  set r := t / ‖v‖
  have finrank_pos_6 : 0 < r := div_pos h_t_pos v_none_eq_x
  set x : E := r • v
  have hx : ‖x‖ = t := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos finrank_pos_6, r]
    field_simp
  have opaque_X_property_from_group_data : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → y + ζ • x ∈ ball y δ := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hx]
    calc ‖ζ‖ * t ≤ 1 * t := by gcongr
      _ ≤ δ / 2 := by rw [one_mul]; exact min_le_right _ _
      _ < δ := by linarith
  have hD : ∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • x ∈ Ω := fun ζ hζ =>
    (hball _ (opaque_X_property_from_group_data ζ (by simpa using hζ))).2
  have h_subharmonic_2 := hw.2 y x hD
  set Q : ℂ → ℝ := fun ζ => (w y + ε * ‖x‖ ^ 2 / 2) + ζ.re * D x + ζ.im * D (I • x) +
    (ζ.re ^ 2 * (B x x / 2) + ζ.re * ζ.im * ((B x (I • x) + B (I • x) x) / 2) +
      ζ.im ^ 2 * (B (I • x) (I • x) / 2))
  have hQ : ∀ ζ : ℂ, ‖ζ‖ = 1 → w (y + ζ • x) ≤ Q ζ := by
    intro ζ hζ
    have h1 := (hball _ (opaque_X_property_from_group_data ζ hζ.le)).1
    have hloc : w (y + ζ • x) ≤ w y - ψ y + ψ (y + ζ • x) := by
      have := h1.1; simp only [Pi.sub_apply] at this; linarith
    have hnx : ‖ζ • x‖ = ‖x‖ := by rw [norm_smul, hζ, one_mul]
    have hT' := hT (ζ • x) (by rw [hnx, hx]; exact min_le_left _ _)
    rw [hnx] at hT'
    have exp_nilpotent_intertiner : D (ζ • x) + B (ζ • x) (ζ • x) / 2 = ζ.re * D x + ζ.im * D (I • x) +
        (ζ.re ^ 2 * (B x x / 2) + ζ.re * ζ.im * ((B x (I • x) + B (I • x) x) / 2) +
          ζ.im ^ 2 * (B (I • x) (I • x) / 2)) := by
      rw [complex_smul_decomposition_subharmonic_mean_value_property ζ x]
      simp only [map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul]
      ring
    simp only [Q]
    linarith
  have q_continuous : Continuous Q := by fun_prop
  have h_is_integral_3 : CircleIntegrable Q 0 1 := q_continuous.continuousOn.circleIntegrable zero_le_one
  have h_eq_case : CircleIntegrable (fun ζ => w (y + ζ • x)) 0 1 := by
    have hmeas : Measurable (fun θ => w (y + circleMap 0 1 θ • x)) := by
      refine UpperSemicontinuous.measurable (fun θ => ?_)
      have hm : y + circleMap 0 1 θ • x ∈ Ω := hD _ (by simp)
      exact UpperSemicontinuousAt.comp (f := w) (g := fun θ => y + circleMap 0 1 θ • x)
        (usc_within_at_to_at (hw.1.1 _ hm) (sym_implies.mem_nhds hm)) (by fun_prop)
    refine IntervalIntegrable.mono_fun' (g := fun θ => |b| + |Q (circleMap 0 1 θ)|)
      (by apply Continuous.intervalIntegrable; fun_prop) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun θ => ?_)
    have hs : ‖circleMap 0 1 θ‖ = 1 := by simp
    have h1 := hQ _ hs
    have h2 := (hball _ (opaque_X_property_from_group_data _ hs.le)).1.2
    show ‖w (y + circleMap 0 1 θ • x)‖ ≤ |b| + |Q (circleMap 0 1 θ)|
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> cases abs_cases b <;> cases abs_cases (Q (circleMap 0 1 θ)) <;> linarith
  have hmono : Real.circleAverage (fun ζ => w (y + ζ • x)) 0 1 ≤ Real.circleAverage Q 0 1 :=
    Real.circleAverage_mono h_eq_case h_is_integral_3 (fun ζ hζ => hQ ζ (by simpa using hζ))
  have h_majorant_bound : Real.circleAverage Q 0 1 = w y + ε * ‖x‖ ^ 2 / 2 +
      (B x x / 2 + B (I • x) (I • x) / 2) / 2 := circle_average_quadratic_form _ _ _ _ _ _
  have h_main_hypothesis_2 : (B x x + B (I • x) (I • x)) / 4 = r ^ 2 * L := by
    simp only [x, L, complex_hessian_quadratic_form_main_multivariable_approximation, B]
    rw [smul_comm I r v]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hxv : ‖x‖ = r * ‖v‖ := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos finrank_pos_6]
  have hfin : ε * ‖x‖ ^ 2 / 2 = -(r ^ 2 * L) / 2 := by
    rw [hxv, set_eps]; field_simp
  have h_not_ge : r ^ 2 * L < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
  linarith

end height_bound_ackermann_19_transcendence_schanuel

theorem subharmonic_implies_mean_value {n : ℕ} {Ω : Set (complex_vector_main_multivariable_approximation n)} {w : complex_vector_main_multivariable_approximation n → ℝ} (sym_implies : IsOpen Ω)
    (hw : subharmonic_on_domain Ω w) : viscosity_subsolution Ω w :=
  fun _ hy _ hψ hmax v => second_derivative_nonneg_at_max sym_implies hw hy hψ hmax v

end bounded_height_framework.main_multivariable_approximation.subharmonic_mean_value_property
