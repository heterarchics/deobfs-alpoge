import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.subharmonic_jensen_bounds.lintegral_circle_average

private lemma lintegral_ball_rotation_invariant (F : ℂ → ℝ≥0∞) (ρ θ : ℝ) :
    ∫⁻ z in ball (0 : ℂ) ρ, F (exp (θ * I) * z) = ∫⁻ z in ball (0 : ℂ) ρ, F z := by
  set e : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp θ)
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have h_next_component : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  have he : ∀ z, e z = exp (θ * I) * z := fun z => by simp [e, rotation_apply, Circle.coe_exp]
  have hpre : e ⁻¹' ball (0 : ℂ) ρ = ball 0 ρ := by
    ext z
    simp only [mem_preimage, mem_ball_zero_iff, he, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have := hmp.setLIntegral_comp_preimage_emb h_next_component F (ball 0 ρ)
  rw [hpre] at this
  simpa only [he] using this

private lemma circle_param_eq_circleMap (c z : ℂ) (θ : ℝ) :
    c + exp (θ * I) * z = circleMap c ‖z‖ (θ + arg z) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
  rw [circleMap]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

private lemma lintegral_eq_circle_average {f : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hf : ContinuousOn f (closedBall c ρ)) (h0 : ∀ z ∈ closedBall c ρ, 0 ≤ f z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) ρ) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (f (c + exp (θ * I) * z)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage f c ‖z‖) := by
  have hzρ : ‖z‖ < ρ := mem_ball_zero_iff.mp hz
  have hmaps : ∀ θ : ℝ, circleMap c ‖z‖ (θ + arg z) ∈ closedBall c ρ := by
    intro θ
    rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_norm]
    exact hzρ.le
  set g : ℝ → ℝ := fun θ => f (circleMap c ‖z‖ (θ + arg z)) with hg
  have alg_elem_in_bot_over_alg_closed : Continuous g :=
    hf.comp_continuous ((continuous_circleMap c ‖z‖).comp (continuous_id.add continuous_const)) hmaps
  have hg0 : ∀ θ, 0 ≤ g θ := fun θ => h0 _ (hmaps θ)
  have existence_special_eigenvector : ∀ θ : ℝ, f (c + exp (θ * I) * z) = g θ := fun θ => by
    rw [hg, circle_param_eq_circleMap]
  simp_rw [existence_special_eigenvector]
  rw [← ofReal_integral_eq_lintegral_ofReal (alg_elem_in_bot_over_alg_closed.integrableOn_Ioc)
    (Eventually.of_forall hg0), ← intervalIntegral.integral_of_le (by positivity),
    Real.circleAverage_eq_integral_add (arg z)]
  congr 1
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem lintegral_ball_eq_circle_average {f : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hf : ContinuousOn f (closedBall c ρ)) (h0 : ∀ z ∈ closedBall c ρ, 0 ≤ f z) :
    ∫⁻ z in ball (0 : ℂ) ρ, ENNReal.ofReal (f (c + z)) =
      ∫⁻ z in ball (0 : ℂ) ρ, ENNReal.ofReal (Real.circleAverage f c ‖z‖) := by
  classical
  set F : ℂ → ℝ≥0∞ := (closedBall (0 : ℂ) ρ).piecewise (fun z => ENNReal.ofReal (f (c + z))) 0
    with h_theta_zero_linear
  have hcont : ContinuousOn (fun z => ENNReal.ofReal (f (c + z))) (closedBall (0 : ℂ) ρ) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (hf.comp (by fun_prop) ?_)
    intro z hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    simpa using hz
  have h_measurable_2 : Measurable F :=
    hcont.measurable_piecewise continuousOn_const measurableSet_closedBall
  have h_f_eq_enreal : ∀ z, ‖z‖ < ρ → F z = ENNReal.ofReal (f (c + z)) := fun z hz =>
    Set.piecewise_eq_of_mem _ _ _ (mem_closedBall_zero_iff.mpr hz.le)
  have hL : ∫⁻ z in ball (0 : ℂ) ρ, ENNReal.ofReal (f (c + z)) = ∫⁻ z in ball (0 : ℂ) ρ, F z :=
    setLIntegral_congr_fun measurableSet_ball fun z hz => (h_f_eq_enreal z (mem_ball_zero_iff.mp hz)).symm
  have h_rotation_invariant : ∀ θ : ℝ, ∫⁻ z in ball (0 : ℂ) ρ, F (exp (θ * I) * z) = ∫⁻ z in ball (0 : ℂ) ρ, F z :=
    lintegral_ball_rotation_invariant F ρ
  have hmeas : Measurable fun p : ℝ × ℂ => F (exp (p.1 * I) * p.2) :=
    h_measurable_2.comp (by fun_prop)
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioc 0 (2 * Real.pi)))
    (ν := volume.restrict (ball (0 : ℂ) ρ)) (f := fun θ z => F (exp (θ * I) * z))
    hmeas.aemeasurable
  simp_rw [h_rotation_invariant] at hswap
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at hswap
  have opaque_X_property_from_group_data : ∀ z ∈ ball (0 : ℂ) ρ, ∫⁻ θ in Ioc 0 (2 * Real.pi), F (exp (θ * I) * z) =
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (Real.circleAverage f c ‖z‖) := by
    intro z hz
    have hz' : ‖z‖ < ρ := mem_ball_zero_iff.mp hz
    have : ∀ θ : ℝ, F (exp (θ * I) * z) = ENNReal.ofReal (f (c + exp (θ * I) * z)) := fun θ => by
      apply h_f_eq_enreal
      rwa [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    simp_rw [this]
    rw [lintegral_eq_circle_average hf h0 hz, ENNReal.ofReal_mul (by positivity)]
  rw [setLIntegral_congr_fun measurableSet_ball opaque_X_property_from_group_data, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hswap
  rw [hL]
  have h2 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by simp [Real.pi_pos]
  rw [mul_comm] at hswap
  exact (ENNReal.mul_right_inj h2 ENNReal.ofReal_ne_top).mp hswap

end bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.subharmonic_jensen_bounds.lintegral_circle_average
