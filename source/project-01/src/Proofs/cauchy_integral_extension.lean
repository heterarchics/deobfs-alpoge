import Mathlib

open Metric Set Filter Topology Complex Real MeasureTheory

namespace bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.analytic_factorization_2.cauchy_integral_extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma annulus_is_open_cauchy_integral_extension (r R : ℝ) : IsOpen {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma contour_integral_radius_invariance_cauchy_integral_extension {f : ℂ → E} {r R a b : ℝ}
    (hf : DifferentiableOn ℂ f {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}) (ha : r < a) (ha0 : 0 < a)
    (hb : b < R) (hab : a ≤ b) : (∮ z in C(0, b), f z) = ∮ z in C(0, a), f z := by
  have hsub : closedBall (0 : ℂ) b \ ball 0 a ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
    intro z hz
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
    exact ⟨ha.trans_le hz.2, hz.1.trans_lt hb⟩
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable ha0 hab countable_empty
    (hf.continuousOn.mono hsub) fun z hz => ?_
  exact hf.differentiableAt ((annulus_is_open_cauchy_integral_extension r R).mem_nhds
    (hsub ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩))

private lemma cauchy_kernel_has_sum [CompleteSpace E] {f : ℂ → E} {s : ℝ} {z : ℂ} (hf : CircleIntegrable f 0 s)
    (hs : 0 < s) (hz : s < ‖z‖) :
    HasSum (fun n : ℕ => ∮ ζ in C(0, s), (-(z⁻¹ * (ζ / z) ^ n)) • f ζ)
      (∮ ζ in C(0, s), (ζ - z)⁻¹ • f ζ) := by
  have norm_nonneg_z : z ≠ 0 := norm_pos_iff.mp (hs.trans hz)
  have hq : s / ‖z‖ ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hs.le (norm_nonneg z), (div_lt_one (hs.trans hz)).2 hz⟩
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n θ => s * (‖z‖⁻¹ * (s / ‖z‖) ^ n) * ‖f (circleMap 0 s θ)‖) (fun n => ?_) (fun n => ?_)
      ?_ ?_ ?_
  · simp only [deriv_circleMap]
    apply_rules [AEStronglyMeasurable.smul, hf.def'.1] <;> apply Measurable.aestronglyMeasurable
    · fun_prop
    · fun_prop
  · refine Eventually.of_forall fun θ _ => ?_
    simp [norm_smul, abs_of_pos hs, div_pow, mul_assoc]
  · exact Eventually.of_forall fun _ _ =>
      ((summable_geometric_of_lt_one hq.1 hq.2).mul_left _).mul_left _ |>.mul_right _
  · simp only [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hq.1 hq.2]
    exact (hf.norm.const_mul _)
  · refine Eventually.of_forall fun θ _ => HasSum.const_smul _ ?_
    refine HasSum.smul_const ?_ _
    have hθ : ‖circleMap 0 s θ / z‖ < 1 := by
      rw [norm_div, norm_circleMap_zero, abs_of_pos hs]; exact (div_lt_one (hs.trans hz)).2 hz
    have h1 : (1 : ℂ) - circleMap 0 s θ / z ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [← h, norm_one] at hθ; exact lt_irrefl _ hθ
    convert ((hasSum_geometric_of_norm_lt_one hθ).mul_left (-z⁻¹)) using 1
    · ext n; ring
    · have h2 : circleMap 0 s θ - z ≠ 0 := by
        intro h; rw [sub_eq_zero] at h; apply h1; rw [h, div_self norm_nonneg_z, sub_self]
      have h3 : z - circleMap 0 s θ ≠ 0 := fun h => h2 (by rw [← neg_sub, h, neg_zero])
      rw [one_sub_div norm_nonneg_z, inv_div, ← neg_sub z, inv_neg]
      field_simp

private lemma vanishing_moments_implies_zero_integral [CompleteSpace E] {f : ℂ → E} {s : ℝ} {z : ℂ} (hf : CircleIntegrable f 0 s)
    (hs : 0 < s) (hz : s < ‖z‖) (h : ∀ n : ℕ, (∮ ζ in C(0, s), ζ ^ n • f ζ) = 0) :
    (∮ ζ in C(0, s), (ζ - z)⁻¹ • f ζ) = 0 := by
  refine (cauchy_kernel_has_sum hf hs hz).unique ?_
  convert hasSum_zero with n
  have : ∀ ζ : ℂ, (-(z⁻¹ * (ζ / z) ^ n)) • f ζ = (-(z⁻¹ * z⁻¹ ^ n)) • (ζ ^ n • f ζ) := by
    intro ζ; rw [smul_smul, div_pow, div_eq_mul_inv, inv_pow]; congr 1; ring
  simp only [this, circleIntegral.integral_smul, h n, smul_zero]

private lemma cauchy_integral_formula_difference [CompleteSpace E] {F : ℂ → E} {r R s ρ : ℝ} {z : ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}) (hs : r < s) (hs0 : 0 < s)
    (log_height_upper_bound_height_bounds_and_monotonicity : s < ‖z‖) (hzρ : ‖z‖ < ρ) (hρ : ρ < R) :
    (2 * π * I : ℂ) • F z =
      (∮ ζ in C(0, ρ), (ζ - z)⁻¹ • F ζ) - ∮ ζ in C(0, s), (ζ - z)⁻¹ • F ζ := by
  have hA : {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} ∈ 𝓝 z :=
    (annulus_is_open_cauchy_integral_extension r R).mem_nhds ⟨hs.trans log_height_upper_bound_height_bounds_and_monotonicity, hzρ.trans hρ⟩
  have hg := (Complex.differentiableOn_dslope hA).2 hF
  have key := contour_integral_radius_invariance_cauchy_integral_extension hg hs hs0 hρ (log_height_upper_bound_height_bounds_and_monotonicity.trans hzρ).le
  have h_delta_bound_7 : 0 < ρ := hs0.trans (log_height_upper_bound_height_bounds_and_monotonicity.trans hzρ)
  have hcont : ∀ t : ℝ, r < t → t < R → ContinuousOn F (sphere (0 : ℂ) t) := fun t h1 h2 =>
    hF.continuousOn.mono fun w hw => by
      rw [mem_sphere_zero_iff_norm] at hw; exact ⟨hw ▸ h1, hw ▸ h2⟩
  have kernel_nonzero : ∀ t : ℝ, t ≠ ‖z‖ → ∀ w ∈ sphere (0 : ℂ) t, w - z ≠ 0 := by
    intro t ht w hw h
    rw [sub_eq_zero] at h; rw [mem_sphere_zero_iff_norm, h] at hw; exact ht hw.symm
  have hsplit : ∀ t : ℝ, 0 < t → r < t → t < R → t ≠ ‖z‖ →
      (∮ ζ in C(0, t), dslope F z ζ) =
        (∮ ζ in C(0, t), (ζ - z)⁻¹ • F ζ) - (∮ ζ in C(0, t), (ζ - z)⁻¹) • F z := by
    intro t height_of_finite_family_nonneg flat_subproperty_from_valuation_separation height_of_pair_u_one h_height_pair_u_one
    have hinv : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere (0 : ℂ) t) :=
      (continuousOn_id.sub continuousOn_const).inv₀ (kernel_nonzero t h_height_pair_u_one)
    have h1 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • F ζ) 0 t :=
      ContinuousOn.circleIntegrable height_of_finite_family_nonneg.le (hinv.smul (hcont t flat_subproperty_from_valuation_separation height_of_pair_u_one))
    have h2 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • F z) 0 t :=
      ContinuousOn.circleIntegrable height_of_finite_family_nonneg.le (hinv.smul continuousOn_const)
    rw [← circleIntegral.integral_smul_const, ← circleIntegral.integral_sub h1 h2]
    refine circleIntegral.integral_congr height_of_finite_family_nonneg.le fun w hw => ?_
    rw [dslope_of_ne _ (sub_ne_zero.mp (kernel_nonzero t h_height_pair_u_one w hw)), slope_def_module, smul_sub]
  rw [hsplit ρ h_delta_bound_7 (hs.trans (log_height_upper_bound_height_bounds_and_monotonicity.trans hzρ)) hρ hzρ.ne', hsplit s hs0 hs
    ((log_height_upper_bound_height_bounds_and_monotonicity.trans hzρ).trans hρ) log_height_upper_bound_height_bounds_and_monotonicity.ne, circleIntegral.integral_sub_inv_of_mem_ball
    (mem_ball_zero_iff.2 hzρ)] at key
  have h0 : (∮ ζ in C(0, s), (ζ - z)⁻¹) = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hs0.le countable_empty
      (ContinuousOn.inv₀ (f := fun ζ : ℂ => ζ - z) (by fun_prop) fun w hw h => ?_) fun w hw => ?_
    · rw [sub_eq_zero] at h; rw [mem_closedBall_zero_iff, h] at hw; exact absurd hw (not_le.2 log_height_upper_bound_height_bounds_and_monotonicity)
    · have hw' : w - z ≠ 0 := fun h => by
        rw [sub_eq_zero] at h
        have hw1 := hw.1
        rw [mem_ball_zero_iff, h] at hw1; exact absurd hw1 (not_lt.2 log_height_upper_bound_height_bounds_and_monotonicity.le)
      exact (differentiableAt_id.sub_const z).inv hw'
  rw [h0, zero_smul, sub_zero] at key
  rw [← key]; abel

theorem holomorphic_extension_from_vanishing_moments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ℂ → E} {r R : ℝ} (hr : r < 1) (hR : 1 < R)
    (hF : DifferentiableOn ℂ F {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (h : ∀ n : ℕ, (∮ z in C(0, 1), z ^ n • F z) = 0) :
    ∃ F' : ℂ → E, DifferentiableOn ℂ F' (ball 0 R) ∧ EqOn F' F {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact ⟨F, hF.mono fun z hz => ⟨hr0.trans_le (norm_nonneg z), mem_ball_zero_iff.1 hz⟩,
      fun z _ => rfl⟩
  have h_sphere_subset : ∀ t : ℝ, r < t → t < R → sphere (0 : ℂ) t ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} :=
    fun t h1 h2 w hw => by rw [mem_sphere_zero_iff_norm] at hw; exact ⟨hw ▸ h1, hw ▸ h2⟩
  have h_homogeneous_in_set : ∀ s, r < s → s < R → ∀ n : ℕ, (∮ ζ in C(0, s), ζ ^ n • F ζ) = 0 := by
    intro s hs1 pfaffian_as_determinant_of_submatrix n
    have hd : DifferentiableOn ℂ (fun ζ => ζ ^ n • F ζ) {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} :=
      DifferentiableOn.smul (by fun_prop) hF
    have hs0 : 0 < s := hr0.trans_lt hs1
    rcases le_total s 1 with hs | hs
    · rw [← contour_integral_radius_invariance_cauchy_integral_extension hd hs1 hs0 hR hs]; exact h n
    · rw [contour_integral_radius_invariance_cauchy_integral_extension hd hr one_pos pfaffian_as_determinant_of_submatrix hs]; exact h n
  set ρ : ℂ → ℝ := fun z => (max ‖z‖ 1 + R) / 2 with h_rho_def_2
  have hmax : ∀ z : ℂ, ‖z‖ < R → max ‖z‖ 1 < R := fun z hz => max_lt hz hR
  have rho_cont_diff : ∀ z : ℂ, ‖z‖ < R → 1 < ρ z := fun z hz => by
    have := hmax z hz; have := le_max_right ‖z‖ 1; simp only [h_rho_def_2]; linarith
  have h_rho_bound_6 : ∀ z : ℂ, ‖z‖ < R → ρ z < R := fun z hz => by
    have := hmax z hz; simp only [h_rho_def_2]; linarith
  have norm_lt_rho : ∀ z : ℂ, ‖z‖ < R → ‖z‖ < ρ z := fun z hz => by
    have := hmax z hz; have := le_max_left ‖z‖ 1; simp only [h_rho_def_2]; linarith
  have hindep : ∀ z : ℂ, ∀ a b : ℝ, ‖z‖ < a → 1 < a → a ≤ b → b < R →
      (∮ ζ in C(0, b), (ζ - z)⁻¹ • F ζ) = ∮ ζ in C(0, a), (ζ - z)⁻¹ • F ζ := by
    intro z a b hza ha hab hb
    have hd : DifferentiableOn ℂ (fun ζ => (ζ - z)⁻¹ • F ζ)
        {w : ℂ | max ‖z‖ r < ‖w‖ ∧ ‖w‖ < R} := by
      refine DifferentiableOn.smul (DifferentiableOn.inv (by fun_prop) fun w hw h0 => ?_)
        (hF.mono fun w hw => ⟨(le_max_right _ _).trans_lt hw.1, hw.2⟩)
      rw [sub_eq_zero] at h0; rw [h0] at hw; exact absurd hw.1 (not_lt.2 (le_max_left _ _))
    exact contour_integral_radius_invariance_cauchy_integral_extension hd (max_lt hza (hr.trans ha)) (zero_lt_one.trans ha) hb hab
  refine ⟨fun z => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, ρ z), (ζ - z)⁻¹ • F ζ, ?_, ?_⟩
  · intro z0 norm_nonneg_z
    rw [mem_ball_zero_iff] at norm_nonneg_z
    have h_delta_bound_7 : 0 < ρ z0 := zero_lt_one.trans (rho_cont_diff z0 norm_nonneg_z)
    have hci : CircleIntegrable F 0 (ρ z0) := ContinuousOn.circleIntegrable h_delta_bound_7.le
      (hF.continuousOn.mono (h_sphere_subset _ (hr.trans (rho_cont_diff z0 norm_nonneg_z)) (h_rho_bound_6 z0 norm_nonneg_z)))
    have hc0 : (((ρ z0).toNNReal : NNReal) : ℝ) = ρ z0 := Real.coe_toNNReal _ h_delta_bound_7.le
    have hps := hasFPowerSeriesOn_cauchy_integral (c := 0) (R := (ρ z0).toNNReal)
      (by rw [hc0]; exact hci) (by rwa [Real.toNNReal_pos])
    have hd := (hps.analyticAt_of_mem (by
      rw [Metric.eball_coe, hc0]; exact mem_ball_zero_iff.2 (norm_lt_rho z0 norm_nonneg_z))).differentiableAt
    rw [hc0] at hd
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    have hnhds : {w : ℂ | ‖w‖ < ρ z0 ∧ ‖w‖ < R} ∈ 𝓝 z0 :=
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨norm_lt_rho z0 norm_nonneg_z, norm_nonneg_z⟩
    filter_upwards [hnhds] with w hw
    congr 1
    rcases le_total (ρ w) (ρ z0) with hle | hle
    · exact (hindep w _ _ (norm_lt_rho w hw.2) (rho_cont_diff w hw.2) hle (h_rho_bound_6 z0 norm_nonneg_z)).symm
    · exact hindep w _ _ hw.1 (rho_cont_diff z0 norm_nonneg_z) hle (h_rho_bound_6 w hw.2)
  · intro z hz
    obtain ⟨h1, h2⟩ := hz
    have hs : r < (r + ‖z‖) / 2 := by linarith
    have hs0 : 0 < (r + ‖z‖) / 2 := by linarith
    have log_height_upper_bound_height_bounds_and_monotonicity : (r + ‖z‖) / 2 < ‖z‖ := by linarith
    have key := cauchy_integral_formula_difference hF hs hs0 log_height_upper_bound_height_bounds_and_monotonicity (norm_lt_rho z h2) (h_rho_bound_6 z h2)
    have hci : CircleIntegrable F 0 ((r + ‖z‖) / 2) := ContinuousOn.circleIntegrable hs0.le
      (hF.continuousOn.mono (h_sphere_subset _ hs (log_height_upper_bound_height_bounds_and_monotonicity.trans h2)))
    rw [vanishing_moments_implies_zero_integral hci hs0 log_height_upper_bound_height_bounds_and_monotonicity (h_homogeneous_in_set _ hs (log_height_upper_bound_height_bounds_and_monotonicity.trans h2)), sub_zero] at key
    show (2 * π * I : ℂ)⁻¹ • _ = F z
    rw [← key, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]

end bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.analytic_factorization_2.cauchy_integral_extension
