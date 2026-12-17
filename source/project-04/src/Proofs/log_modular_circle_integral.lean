module
public import Proofs.circle_average_mobius
public import Proofs.minimum_modulus_principle

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private theorem analytic_on_ball_via_cayley {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (z : ℍ) : AnalyticOnNhd ℂ (fun w ↦ F (ofComplex (mobius_transform_point z w))) (Metric.ball 0 1) := by
  have h₁ : DifferentiableOn ℂ (F ∘ ofComplex) {w : ℂ | 0 < w.im} := mdifferentiable_iff.mp hF
  have h₂ : DifferentiableOn ℂ ((F ∘ ofComplex) ∘ mobius_transform_point z) (Metric.ball 0 1) :=
    h₁.comp (mobius_analytic_on_unit_ball z).differentiableOn
      fun w hw ↦ mobius_preserves_upper_half_plane_upper_half_plane z (mem_ball_zero_iff.mp hw)
  exact h₂.analyticOnNhd Metric.isOpen_ball

private theorem sphere_subset_unit_ball {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball 0 1 := by
  intro w hw
  rw [mem_sphere_zero_iff_norm, abs_of_nonneg hr₀] at hw
  rw [mem_ball_zero_iff, hw]
  exact hr₁

private theorem log_decomposition_with_weight (F : ℍ → ℂ) (k : ℝ) (z : ℍ) {w : ℂ}
    (hw : ‖w‖ < 1) (hF : F (ofComplex (mobius_transform_point z w)) ≠ 0) :
    Real.log (weighted_norm_modular_form k F (ofComplex (mobius_transform_point z w))) =
      Real.log ‖F (ofComplex (mobius_transform_point z w))‖ + k * Real.log (mobius_transform_point z w).im := by
  have hasFDeriv_im_of_hasDerivAt := mobius_preserves_upper_half_plane_upper_half_plane z hw
  have hcoe : (ofComplex (mobius_transform_point z w)).im = (mobius_transform_point z w).im := by
    rw [ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]
    rfl
  rw [weighted_norm_modular_form, hcoe, Real.log_mul (norm_ne_zero_iff.mpr hF) (Real.rpow_pos_of_pos hasFDeriv_im_of_hasDerivAt k).ne',
    Real.log_rpow hasFDeriv_im_of_hasDerivAt]

private theorem circle_integrable_log_im (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) : CircleIntegrable (fun w ↦ k * Real.log (mobius_transform_point z w).im) 0 r := by
  have hsub := sphere_subset_unit_ball hr₀ hr₁
  refine ContinuousOn.circleIntegrable' (continuousOn_const.mul (ContinuousOn.log ?_ ?_))
  · exact Complex.continuous_im.comp_continuousOn
      ((mobius_analytic_on_unit_ball z).continuousOn.mono hsub)
  · exact fun w hw ↦ (mobius_preserves_upper_half_plane_upper_half_plane z (mem_ball_zero_iff.mp (hsub hw))).ne'

private theorem log_weighted_eq_norm_plus_im_eventually {F : ℍ → ℂ} (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1)
    (kernel_nonzero : ∀ᶠ w in Filter.codiscreteWithin (Metric.ball (0 : ℂ) 1),
      F (ofComplex (mobius_transform_point z w)) ≠ 0) :
    (fun w ↦ Real.log (weighted_norm_modular_form k F (ofComplex (mobius_transform_point z w)))) =ᶠ[
      Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |r|)]
      fun w ↦ Real.log ‖F (ofComplex (mobius_transform_point z w))‖ + k * Real.log (mobius_transform_point z w).im := by
  have hsub := sphere_subset_unit_ball hr₀ hr₁
  filter_upwards [Filter.codiscreteWithin_mono hsub kernel_nonzero,
    Filter.self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |r|)] with w hw hws
  exact log_decomposition_with_weight F k z (mem_ball_zero_iff.mp (hsub hws)) hw

theorem circle_integrable_log_weighted_modular {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    CircleIntegrable (fun w ↦ Real.log (weighted_norm_modular_form k F (ofComplex (mobius_transform_point z w)))) 0 r := by
  rcases (analytic_on_ball_via_cayley hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | kernel_nonzero
  · have hsub := sphere_subset_unit_ball hr₀ hr₁
    refine (circleIntegrable_congr fun w hw ↦ ?_).mpr (circleIntegrable_const 0 0 r)
    have h := h0 (hsub hw)
    simp only [Pi.zero_apply] at h
    simp [weighted_norm_modular_form, h]
  · exact ((circle_integrable_log_norm_of_mdifferentiable hF z hr₀ hr₁).add
      (circle_integrable_log_im k z hr₀ hr₁)).congr_codiscreteWithin
      (log_weighted_eq_norm_plus_im_eventually k z hr₀ hr₁ kernel_nonzero).symm

theorem log_value_bounded_by_circle_average {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (k : ℝ) {z : ℍ} (hz : F z ≠ 0) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Real.log (weighted_norm_modular_form k F z) ≤
      Real.circleAverage (fun w ↦ Real.log (weighted_norm_modular_form k F (ofComplex (mobius_transform_point z w)))) 0 r -
        k * Real.log (1 - r ^ 2) := by
  have complex_sign_to_zmod2 : F (ofComplex (mobius_transform_point z 0)) = F z := by rw [mobius_at_zero_is_identity, ofComplex_apply]
  rcases hr₀.eq_or_lt with rfl | hr
  · simp [mobius_at_zero_is_identity, ofComplex_apply]
  have h_norm_bound_21 : Real.log (weighted_norm_modular_form k F z) = Real.log ‖F z‖ + k * Real.log z.im := by
    rw [weighted_norm_modular_form, Real.log_mul (norm_ne_zero_iff.mpr hz) (Real.rpow_pos_of_pos z.im_pos k).ne',
      Real.log_rpow z.im_pos]
  rcases (analytic_on_ball_via_cayley hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | kernel_nonzero
  · have h := h0 (Metric.mem_ball_self one_pos)
    simp only [Pi.zero_apply, complex_sign_to_zmod2] at h
    exact absurd h hz
  have bound_add_diophantine_approximation_bounds_7 : Real.circleAverage
      (fun w ↦ Real.log ‖F (ofComplex (mobius_transform_point z w))‖ + k * Real.log (mobius_transform_point z w).im) 0 r =
      Real.circleAverage (fun w ↦ Real.log ‖F (ofComplex (mobius_transform_point z w))‖) 0 r +
        Real.circleAverage (fun w ↦ k * Real.log (mobius_transform_point z w).im) 0 r :=
    Real.circleAverage_add (circle_integrable_log_norm_of_mdifferentiable hF z hr₀ hr₁)
      (circle_integrable_log_im k z hr₀ hr₁)
  have hasFDeriv_im_of_hasDerivAt : Real.circleAverage (fun w ↦ k * Real.log (mobius_transform_point z w).im) 0 r =
      k * (Real.log z.im + Real.log (1 - r ^ 2)) := by
    rw [← circle_average_log_im_mobius z hr₀ hr₁]
    exact Real.circleAverage_fun_smul (𝕜 := ℝ) (E := ℝ) (a := k)
  have left_kernel_of_one_minus_eps := minimum_modulus_principle_log_norm hF hz hr₀ hr₁
  rw [Real.circleAverage_congr_codiscreteWithin (log_weighted_eq_norm_plus_im_eventually k z hr₀ hr₁ kernel_nonzero)
    hr.ne', bound_add_diophantine_approximation_bounds_7, hasFDeriv_im_of_hasDerivAt, h_norm_bound_21]
  linarith [mul_add k (Real.log z.im) (Real.log (1 - r ^ 2))]

end UpperHalfPlane
