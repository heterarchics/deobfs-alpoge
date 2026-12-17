import Proofs.order_weight_cocycle_props

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Real

namespace bounded_height_framework.height_bound_conjectures_2.Order

private lemma eventually_not_in_finset_near_zero (T : Finset ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ T := by
  have h : ((T : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) :=
    (T.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with z hz norm_nonneg_z hypothesis_z
  exact hz ⟨hypothesis_z, norm_nonneg_z⟩

private lemma differentiate_circle_integral {u : ℂ → ℝ} {ρ r : ℝ}
    (hu : ContDiffOn ℝ 1 u (ball 0 ρ \ {0})) (hr : 0 < r) (h_exp_ineq : r < ρ) :
    HasDerivAt (fun s : ℝ => ∫ θ in (0 : ℝ)..2 * π, u (circleMap 0 s θ))
      (∫ θ in (0 : ℝ)..2 * π, fderiv ℝ u (circleMap 0 r θ) (exp (θ * I))) r := by
  set δ := min r (ρ - r) / 2 with hδ
  have hm1 : min r (ρ - r) ≤ r := min_le_left _ _
  have exponential_inverse_for_level_two : min r (ρ - r) ≤ ρ - r := min_le_right _ _
  have h_delta_nonneg : 0 < δ := half_pos (lt_min hr (sub_pos.2 h_exp_ineq))
  have hO : IsOpen (ball (0 : ℂ) ρ \ {0}) := isOpen_ball.sdiff isClosed_singleton
  set K := closedBall (0 : ℂ) (r + δ) ∩ {z | r - δ ≤ ‖z‖} with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have h_k_prop : K ⊆ ball 0 ρ \ {0} := by
    rintro z ⟨coordinate_satisfies_H, hz2⟩
    rw [mem_closedBall_zero_iff] at coordinate_satisfies_H
    have log_house_bound_4 : r - δ ≤ ‖z‖ := hz2
    refine ⟨mem_ball_zero_iff.2 (by linarith), fun hz => ?_⟩
    rw [mem_singleton_iff] at hz
    rw [hz, norm_zero] at log_house_bound_4
    linarith
  have hmem : ∀ s ∈ ball r δ, ∀ θ, circleMap 0 s θ ∈ K := by
    intro s hs θ
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    have hs0 : 0 < s := by linarith
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [norm_circleMap_zero, abs_of_pos hs0]; linarith
    · show r - δ ≤ ‖circleMap 0 s θ‖
      rw [norm_circleMap_zero, abs_of_pos hs0]; linarith
  have hfc := hu.continuousOn_fderiv_of_isOpen hO le_rfl
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hfc.mono h_k_prop)
  have hdiff : ∀ z ∈ K, DifferentiableAt ℝ u z := fun z hz =>
    (hu.differentiableOn one_ne_zero z (h_k_prop hz)).differentiableAt (hO.mem_nhds (h_k_prop hz))
  have hcont : ∀ s ∈ ball r δ, Continuous fun θ => u (circleMap 0 s θ) := fun s hs =>
    hu.continuousOn.comp_continuous (continuous_circleMap 0 s) fun θ => h_k_prop (hmem s hs θ)
  have hcont' : Continuous fun θ : ℝ => fderiv ℝ u (circleMap 0 r θ) (exp (θ * I)) :=
    (hfc.comp_continuous (continuous_circleMap 0 r) fun θ =>
      h_k_prop (hmem r (mem_ball_self h_delta_nonneg) θ)).clm_apply (by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (bound := fun _ => B) (F := fun s θ => u (circleMap 0 s θ))
      (F' := fun s θ => fderiv ℝ u (circleMap 0 s θ) (exp (θ * I)))
      (ball_mem_nhds r h_delta_nonneg)
      (Filter.eventually_of_mem (ball_mem_nhds r h_delta_nonneg) fun s hs => (hcont s hs).aestronglyMeasurable)
      ((hcont r (mem_ball_self h_delta_nonneg)).intervalIntegrable _ _)
      hcont'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ _ s hs => ?_)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ s hs => ?_)).2
  · calc ‖fderiv ℝ u (circleMap 0 s θ) (exp (θ * I))‖
          ≤ ‖fderiv ℝ u (circleMap 0 s θ)‖ * ‖exp (θ * I)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ u (circleMap 0 s θ)‖ := by rw [norm_exp_ofReal_mul_I, mul_one]
      _ ≤ B := hB _ (hmem s hs θ)
  · have h1 : HasDerivAt (fun s : ℝ => circleMap 0 s θ) (exp (θ * I)) s := by
      have := ((hasDerivAt_id s).ofReal_comp).mul_const (exp (θ * I))
      simpa [circleMap] using this
    exact (hdiff _ (hmem s hs θ)).hasFDerivAt.comp_hasDerivAt s h1

private lemma frequent_lower_bound_log_growth {u : ℂ → ℝ} {ρ α C ε : ℝ} (hρ : 0 < ρ)
    (hu : ContDiffOn ℝ 1 u (ball 0 ρ \ {0})) (hε : 0 < ε)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, u (circleMap 0 r θ) ≤ 2 * α * Real.log r + C) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ), 4 * π * α - ε ≤
      ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ u (circleMap 0 r θ) (circleMap 0 r θ) := by
  set M : ℝ → ℝ := fun s => ∫ θ in (0 : ℝ)..2 * π, u (circleMap 0 s θ) with hM
  set D : ℝ → ℝ := fun s => ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ u (circleMap 0 s θ) (exp (θ * I))
    with hD
  have fderiv_integral_x : ∀ s, ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ u (circleMap 0 s θ) (circleMap 0 s θ) =
      s * D s := by
    intro s
    simp only [hD, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hc : circleMap 0 s θ = s • exp (θ * I) := by simp [circleMap, real_smul]
    rw [congrArg (fderiv ℝ u (circleMap 0 s θ)) hc, map_smul, smul_eq_mul]
  have h_deriv_bound_7 : ∀ s, 0 < s → s < ρ → ∀ θ, circleMap 0 s θ ∈ ball (0 : ℂ) ρ \ {0} :=
    fun s hs h_lt_rho θ => ⟨by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hs]; exact h_lt_rho,
      circleMap_ne_center hs.ne'⟩
  set L := 4 * π * α - ε with hL
  by_contra hneg
  rw [not_frequently] at hneg
  obtain ⟨δ, hδ, hsub⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 ((hb.and hneg).and (Ioo_mem_nhdsGT hρ))
  have h_delta_nonneg : (0 : ℝ) < δ := hδ
  have hderiv : ∀ s ∈ Ioo 0 δ,
      HasDerivAt (fun s => M s - L * Real.log s) (D s - L * s⁻¹) s := fun s hs =>
    (differentiate_circle_integral hu hs.1 (hsub hs).2.2).sub
      ((Real.hasDerivAt_log hs.1.ne').const_mul L)
  have hanti : AntitoneOn (fun s => M s - L * Real.log s) (Ioo 0 δ) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 δ)
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · rw [interior_Ioo]; exact fun s hs => (hderiv s hs).hasDerivWithinAt
    · rw [interior_Ioo]
      intro s hs
      have h1 := (hsub hs).1.2
      rw [fderiv_integral_x, not_le] at h1
      have h2 : D s < L * s⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hs.1]; linarith [mul_comm (D s) s]
      linarith
  have h_vanishes_2 : ∀ s ∈ Ioo 0 δ, M s ≤ 2 * π * (2 * α * Real.log s + C) := by
    intro s hs
    have hcs : Continuous fun θ => u (circleMap 0 s θ) :=
      hu.continuousOn.comp_continuous (continuous_circleMap 0 s) (h_deriv_bound_7 s hs.1 (hsub hs).2.2)
    calc M s ≤ ∫ _ in (0 : ℝ)..2 * π, (2 * α * Real.log s + C) :=
          intervalIntegral.integral_mono_on (by positivity) (hcs.intervalIntegrable _ _)
            intervalIntegrable_const fun θ _ => (hsub hs).1.1 θ
      _ = 2 * π * (2 * α * Real.log s + C) := by simp; ring
  set r₀ := δ / 2 with hr₀
  have r0_in_ioo : r₀ ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
  set G := M r₀ - L * Real.log r₀ with hG
  set s := min r₀ (Real.exp ((G - 2 * π * C) / ε - 1)) with hs
  have hs0 : 0 < s := lt_min r0_in_ioo.1 (Real.exp_pos _)
  have hsr : s ≤ r₀ := min_le_left _ _
  have aeval_homogeneous_scaling_span_integrality_transcendence : s ∈ Ioo 0 δ := ⟨hs0, hsr.trans_lt r0_in_ioo.2⟩
  have nonvanishing_log_representation : Real.log s ≤ (G - 2 * π * C) / ε - 1 :=
    (Real.log_le_log hs0 (min_le_right _ _)).trans (Real.log_exp _).le
  have h_dim_bound_10 : G ≤ M s - L * Real.log s := hanti aeval_homogeneous_scaling_span_integrality_transcendence r0_in_ioo hsr
  have h3 := h_vanishes_2 s aeval_homogeneous_scaling_span_integrality_transcendence
  have h4 : ε * Real.log s ≤ G - 2 * π * C - ε := by
    calc ε * Real.log s ≤ ε * ((G - 2 * π * C) / ε - 1) := mul_le_mul_of_nonneg_left nonvanishing_log_representation hε.le
      _ = G - 2 * π * C - ε := by field_simp
  nlinarith

private lemma frequent_lower_bound_via_circle_integral {S : Finset ℂ} {w : ℂ → ℝ} {β : Option ℂ} {α C ε : ℝ}
    {f f' : ℂ → ℂ} (hw : ContDiffOn ℝ 1 w (↑S)ᶜ) (hε : 0 < ε)
    (h_iterate_succ : ∀ r θ, circle_map_with_pole β r θ = f (circleMap 0 r θ))
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ∉ S ∧ HasDerivAt f (f' z) z ∧ ContDiffAt ℝ 1 f z)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, w (circle_map_with_pole β r θ) ≤ 2 * α * Real.log r + C) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ), 4 * π * α - ε ≤ circle_integral_of_form (fun t v => fderiv ℝ w t (-I * v)) β r := by
  obtain ⟨ρ, hρ, h_factorization_2⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hf)
  have cone_satisfaction : ∀ z ∈ ball (0 : ℂ) ρ \ {0},
      f z ∉ S ∧ HasDerivAt f (f' z) z ∧ ContDiffAt ℝ 1 f z :=
    fun z hz => h_factorization_2 (mem_ball.1 hz.1) hz.2
  have hopen : IsOpen ((S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  have f_cont_diff : ∀ z ∈ ball (0 : ℂ) ρ \ {0}, ContDiffAt ℝ 1 w (f z) := fun z hz =>
    hw.contDiffAt (hopen.mem_nhds (cone_satisfaction z hz).1)
  have hu : ContDiffOn ℝ 1 (w ∘ f) (ball 0 ρ \ {0}) := fun z hz =>
    ((f_cont_diff z hz).comp z (cone_satisfaction z hz).2.2).contDiffWithinAt
  have key := frequent_lower_bound_log_growth hρ hu hε (by simpa only [h_iterate_succ, Function.comp_apply] using hb)
  refine (key.and_eventually (Ioo_mem_nhdsGT hρ)).mono fun r ⟨hr, hr'⟩ => hr.trans_eq ?_
  unfold circle_integral_of_form
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hc : circleMap 0 r θ ∈ ball (0 : ℂ) ρ \ {0} :=
    ⟨by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr'.1]; exact hr'.2,
      circleMap_ne_center hr'.1.ne'⟩
  have hfd := (cone_satisfaction _ hc).2.1
  have hl : circle_map_with_pole β r = f ∘ circleMap 0 r := funext (h_iterate_succ r)
  have hd : deriv (circle_map_with_pole β r) θ = f' (circleMap 0 r θ) * (circleMap 0 r θ * I) := by
    rw [hl]; exact (hfd.comp θ (hasDerivAt_circleMap 0 r θ)).deriv
  have hF := ((f_cont_diff _ hc).differentiableAt one_ne_zero).hasFDerivAt.comp (circleMap 0 r θ)
    (hfd.hasFDerivAt.restrictScalars ℝ)
  simp only [hF.fderiv, hd, h_iterate_succ, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  congr 1
  linear_combination (f' (circleMap 0 r θ) * circleMap 0 r θ) * I_sq

theorem log_growth_lower_bound_consequence : log_growth_lower_bound := by
  intro S w β α C ε hw hε hb
  cases β with
  | none =>
    refine frequent_lower_bound_via_circle_integral (f := fun z => z⁻¹) (f' := fun z => -(z ^ 2)⁻¹) hw hε
      (fun r θ => rfl) ?_ hb
    filter_upwards [eventually_not_in_finset_near_zero (S.image Inv.inv), self_mem_nhdsWithin] with z hz norm_nonneg_z
    refine ⟨fun h => hz ?_, hasDerivAt_inv norm_nonneg_z, contDiffAt_inv ℝ norm_nonneg_z⟩
    simpa using Finset.mem_image_of_mem Inv.inv h
  | some b =>
    refine frequent_lower_bound_via_circle_integral (f := fun z => b + z) (f' := fun _ => 1) hw hε
      (fun r θ => by simp [circle_map_with_pole, circleMap]) ?_ hb
    filter_upwards [eventually_not_in_finset_near_zero (S.image (· - b))] with z hz
    refine ⟨fun h => hz ?_, (hasDerivAt_id' z).const_add b,
      (contDiff_const.add contDiff_id).contDiffAt⟩
    simpa using Finset.mem_image_of_mem (· - b) h

end bounded_height_framework.height_bound_conjectures_2.Order
