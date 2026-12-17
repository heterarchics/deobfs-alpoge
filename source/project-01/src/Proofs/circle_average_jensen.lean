import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_jensen_2.circle_average_jensen

theorem circle_average_linearity {f g h : ℂ → ℝ} (hf : CircleIntegrable f 0 1)
    (hg : CircleIntegrable g 0 1) (hh : CircleIntegrable h 0 1) (a b k d : ℝ) :
    Real.circleAverage (fun z => (a * f z + b * (g z + h z) - k) / d) 0 1 =
      (a * Real.circleAverage f 0 1 + b * (Real.circleAverage g 0 1 + Real.circleAverage h 0 1) - k) / d := by
  unfold Real.circleAverage
  have hf' : IntervalIntegrable (fun θ => f (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := hf
  have hg' : IntervalIntegrable (fun θ => g (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := hg
  have hh' : IntervalIntegrable (fun θ => h (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := hh
  simp only [smul_eq_mul]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    intervalIntegral.integral_const]
  · field_simp; ring
  all_goals first
    | exact intervalIntegrable_const
    | exact (IntervalIntegrable.const_mul hf' a).add (IntervalIntegrable.const_mul (hg'.add hh') b)
    | exact IntervalIntegrable.const_mul hf' a
    | exact IntervalIntegrable.const_mul (hg'.add hh') b
    | exact hg'
    | exact hh'

theorem circle_average_monotonicity {f g : ℂ → ℝ} (hf : CircleIntegrable f 0 1)
    (hg : CircleIntegrable g 0 1) (h : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) 1), f z ≤ g z) :
    Real.circleAverage f 0 1 ≤ Real.circleAverage g 0 1 := by
  have h1 : circleMap 0 1 ⁻¹' {z | f z ≤ g z} ∈ codiscrete ℝ :=
    circleMap_preimage_codiscrete one_ne_zero (by rw [abs_one]; exact h)
  have h2 : circleMap 0 1 ⁻¹' {z | f z ≤ g z} ∈ codiscreteWithin (Icc 0 (2 * Real.pi)) :=
    codiscreteWithin_mono (subset_univ _) h1
  have h3 := ae_restrict_le_codiscreteWithin (μ := volume) measurableSet_Icc h2
  unfold Real.circleAverage
  rw [smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact intervalIntegral.integral_mono_ae_restrict (by positivity) hf hg h3

theorem analytic_nonvanishing_on_sphere {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (closedBall 0 1)) (h0 : h 0 ≠ 0) :
    ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) 1), h z ≠ 0 := by
  have := hh.preimage_zero_mem_codiscreteWithin h0 (by simp)
    ((convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.2 zero_le_one))
  exact codiscreteWithin_mono sphere_subset_closedBall this

private theorem punctured_nhds_in_closed_unit_ball {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) :
    ∃ᶠ z in 𝓝[≠] u, z ∈ closedBall (0 : ℂ) 1 := by
  rcases (mem_closedBall.1 hu).lt_or_eq with h | h
  · have : ∀ᶠ z in 𝓝 u, z ∈ closedBall (0 : ℂ) 1 :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball.2 h)) ball_subset_closedBall
    exact (this.filter_mono nhdsWithin_le_nhds).frequently
  · have hc : u ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]; exact hu
    rw [frequently_nhdsWithin_iff]
    refine (mem_closure_iff_frequently.1 hc).mono fun z hz => ⟨ball_subset_closedBall hz, ?_⟩
    rintro rfl
    exact (mem_ball.1 hz).ne h

theorem jensen_inequality_log_meromorphic {f : ℂ → ℂ} (hf : MeromorphicOn f (closedBall 0 1))
    (rational_in_zmultiples_implies_zero : AnalyticAt ℂ f 0) (kernel_nonzero : f 0 ≠ 0) (hbdd : ∃ K, ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ K) :
    Real.log ‖f 0‖ ≤ Real.circleAverage (fun z => Real.log ‖f z‖) 0 1 := by
  obtain ⟨K, hK⟩ := hbdd
  have hf' : MeromorphicOn f (closedBall 0 |(1 : ℝ)|) := by simpa using hf
  rw [hf'.circleAverage_log_norm one_ne_zero, rational_in_zmultiples_implies_zero.meromorphicTrailingCoeffAt_of_ne_zero kernel_nonzero]
  simp only [Real.log_one, mul_zero, add_zero, one_mul, zero_sub, norm_neg]
  refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
  by_cases hu : u ∈ closedBall (0 : ℂ) |(1 : ℝ)|
  · have hu1 : u ∈ closedBall (0 : ℂ) 1 := by simpa using hu
    have add_order_eq_n_2 : 0 ≤ meromorphicOrderAt f u := by
      by_contra hneg
      have ht := tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.1 hneg)
      rw [← tendsto_norm_atTop_iff_cobounded] at ht
      obtain ⟨z, coordinate_satisfies_H, hz2⟩ := ((punctured_nhds_in_closed_unit_ball    hu1).and_eventually
        (ht.eventually_gt_atTop K)).exists
      exact (hK z coordinate_satisfies_H).not_gt hz2
    have log_height_division_bound : (0 : ℝ) ≤ MeromorphicOn.divisor f (closedBall 0 |(1 : ℝ)|) u := by
      rw [MeromorphicOn.divisor_apply hf' hu]
      exact_mod_cast WithTop.untop₀_nonneg.2 add_order_eq_n_2
    rcases eq_or_ne u 0 with rfl | h0
    · simp
    · refine mul_nonneg log_height_division_bound (Real.log_nonneg ?_)
      exact one_le_inv_iff₀.2 ⟨norm_pos_iff.2 h0, by simpa using hu1⟩
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]

end bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_jensen_2.circle_average_jensen
