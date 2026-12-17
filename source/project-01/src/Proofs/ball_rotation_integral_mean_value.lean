import Proofs.subharmonic_viscosity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.ball_rotation_mean_value

open bounded_height_framework_2.main_multivariable_approximation

theorem circle_scalar_measure_preserving (n : ℕ) (a : Circle) :
    MeasurePreserving (fun u : complex_vector_main_multivariable_approximation n => (a : ℂ) • u) volume volume := by
  have := measurePreserving_pi (fun _ : Fin n => (volume : Measure ℂ)) (fun _ => volume)
    (f := fun _ => rotation a) (fun _ => (rotation a).measurePreserving)
  rw [volume_pi]
  convert this using 1
  funext u i
  simp [rotation_apply]

theorem integral_ball_rotation_invariance {n : ℕ} (W : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) (r : ℝ) (a : Circle) :
    ∫ u in ball (0 : complex_vector_main_multivariable_approximation n) r, W (y + (a : ℂ) • u) = ∫ z in ball y r, W z := by
  have ha : (a : ℂ) ≠ 0 := Circle.coe_ne_zero a
  let T : complex_vector_main_multivariable_approximation n ≃ₜ complex_vector_main_multivariable_approximation n := (Homeomorph.smulOfNeZero (a : ℂ) ha).trans (Homeomorph.addLeft y)
  have hT : (T : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) = fun u => y + (a : ℂ) • u := by
    funext u; simp [T]
  have hmp : MeasurePreserving (fun u : complex_vector_main_multivariable_approximation n => y + (a : ℂ) • u) volume volume :=
    (measurePreserving_add_left volume y).comp (circle_scalar_measure_preserving n a)
  have h_next_component : MeasurableEmbedding (fun u : complex_vector_main_multivariable_approximation n => y + (a : ℂ) • u) := by
    rw [← hT]; exact T.measurableEmbedding
  have hpre : (fun u : complex_vector_main_multivariable_approximation n => y + (a : ℂ) • u) ⁻¹' ball y r = ball (0 : complex_vector_main_multivariable_approximation n) r := by
    ext u
    simp [dist_eq_norm, norm_smul]
  rw [← hpre]
  exact hmp.setIntegral_preimage_emb h_next_component W (ball y r)

theorem mean_value_inequality_ball_ball_rotation_mean_value {n : ℕ} {Ω : Set (complex_vector_main_multivariable_approximation n)} {W : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} {r : ℝ}
    (hr : 0 < r) (hW : subharmonic_on_domain Ω W) (hc : ContinuousOn W (closedBall y r)) (sym_implies : closedBall y r ⊆ Ω) :
    W y * volume.real (ball (0 : complex_vector_main_multivariable_approximation n) r) ≤ ∫ z in ball y r, W z := by
  set B := ball (0 : complex_vector_main_multivariable_approximation n) r with hB
  set I := ∫ z in ball y r, W z with hI
  obtain ⟨M, hM⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn hc
  let F : complex_vector_main_multivariable_approximation n × ℝ → ℝ := fun p => W (y + circleMap 0 1 p.2 • p.1)
  have hmem : ∀ u ∈ closedBall (0 : complex_vector_main_multivariable_approximation n) r, ∀ θ : ℝ, y + circleMap 0 1 θ • u ∈ closedBall y r := by
    intro u hu θ
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul] at hu ⊢
    simpa [norm_circleMap_zero] using hu
  have hFc : ContinuousOn F (closedBall (0 : complex_vector_main_multivariable_approximation n) r ×ˢ univ) := by
    refine hc.comp ?_ ?_
    · fun_prop
    · rintro ⟨u, θ⟩ ⟨hu, -⟩
      exact hmem u hu θ
  have h_norm_bound_4 : ∀ p ∈ closedBall (0 : complex_vector_main_multivariable_approximation n) r ×ˢ (univ : Set ℝ), ‖F p‖ ≤ M :=
    fun p hp => hM _ (hmem p.1 hp.1 p.2)
  have h_measurable_ball : MeasurableSet B := measurableSet_ball
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have integrable_on_prod : Integrable F ((volume.restrict B).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
    refine Integrable.of_bound ?_ M ?_
    · rw [Measure.prod_restrict]
      refine (hFc.mono ?_).aestronglyMeasurable (h_measurable_ball.prod measurableSet_Ioc)
      exact prod_mono ball_subset_closedBall (subset_univ _)
    · rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (h_measurable_ball.prod measurableSet_Ioc)).2 (Eventually.of_forall ?_)
      rintro ⟨u, θ⟩ ⟨hu, -⟩
      exact h_norm_bound_4 _ ⟨ball_subset_closedBall hu, mem_univ _⟩
  have hinner : ∀ θ : ℝ, ∫ u in B, F (u, θ) = I := by
    intro θ
    have : circleMap 0 1 θ = ((Circle.exp θ : Circle) : ℂ) := by simp [circleMap, Circle.coe_exp]
    simp only [F, this]
    exact integral_ball_rotation_invariance W y r _
  have h_majorant_bound : ∀ u, Real.circleAverage (fun ζ => W (y + ζ • u)) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F (u, θ) := by
    intro u
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
  have h_integrable_on_3 : Integrable (fun u => ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F (u, θ)) (volume.restrict B) :=
    integrable_on_prod.integral_prod_left
  have hswap : ∫ u in B, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F (u, θ) =
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫ u in B, F (u, θ) :=
    integral_integral_swap (f := fun u θ => F (u, θ)) integrable_on_prod
  have log_bound : ∫ u in B, Real.circleAverage (fun ζ => W (y + ζ • u)) 0 1 = I := by
    simp_rw [h_majorant_bound]
    rw [integral_const_mul, hswap]
    simp_rw [hinner]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul]
    field_simp
    ring
  have existence_special_eigenvector : ∀ u ∈ B, W y ≤ Real.circleAverage (fun ζ => W (y + ζ • u)) 0 1 := by
    intro u hu
    refine hW.2 y u fun ζ hζ => sym_implies ?_
    rw [hB, mem_ball, dist_zero_right] at hu
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, sub_zero] at hζ ⊢
    nlinarith [norm_nonneg ζ, norm_nonneg u]
  have hle : ∫ u in B, W y ≤ ∫ u in B, Real.circleAverage (fun ζ => W (y + ζ • u)) 0 1 := by
    refine setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne)) ?_ h_measurable_ball existence_special_eigenvector
    simp_rw [h_majorant_bound]
    exact h_integrable_on_3.const_mul _
  rw [log_bound, setIntegral_const, smul_eq_mul] at hle
  linarith

end bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.ball_rotation_mean_value
