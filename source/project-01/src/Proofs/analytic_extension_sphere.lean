import Proofs.viscosity_solution_equiv

noncomputable section

open Metric Set Filter Topology Complex Real
open scoped ComplexConjugate

namespace bounded_height_framework_2.main_multivariable_approximation

private lemma real_analytic_extends_to_complex {g : ℝ → ℂ} (hg : AnalyticAt ℝ g 0) :
    ∃ ρ > (0 : ℝ), ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 ρ) ∧ ∀ t : ℝ, |t| < ρ → G t = g t := by
  obtain ⟨p, r, hp⟩ := hg
  obtain ⟨ρ, h_delta_bound_7, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  set q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun n => p.coeff n)
    with hq_def
  have hnorm : ∀ n, ‖q n‖ = ‖p n‖ := fun n => by
    rw [hq_def, FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have delta_bound_hypothesis : p.radius ≤ q.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
    obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius ht
    exact q.le_radius_of_bound C fun n => by rw [hnorm]; exact hC n
  have h_rho_le_q : (ρ : ENNReal) < q.radius := lt_of_lt_of_le hρr (hp.r_le.trans delta_bound_hypothesis)
  have hq := q.hasFPowerSeriesOnBall (lt_of_le_of_lt zero_le h_rho_le_q)
  have h_is_algebraic_3 : ∀ w : ℂ, w ∈ ball (0 : ℂ) ρ → w ∈ eball (0 : ℂ) (ρ : ENNReal) :=
    fun w hw => by rwa [Metric.eball_coe]
  have aeval_in_ring_2 : ∀ t : ℝ, t ∈ ball (0 : ℝ) ρ → t ∈ eball (0 : ℝ) (ρ : ENNReal) :=
    fun t ht => by rwa [Metric.eball_coe]
  refine ⟨ρ, by exact_mod_cast h_delta_bound_7, q.sum, fun w hw => hq.analyticAt_of_mem ?_, fun t ht => ?_⟩
  · exact Metric.eball_subset_eball h_rho_le_q.le (h_is_algebraic_3 w hw)
  · have ht' : t ∈ eball (0 : ℝ) r :=
      Metric.eball_subset_eball hρr.le (aeval_in_ring_2 t (by rwa [mem_ball_zero_iff, Real.norm_eq_abs]))
    have hs := hp.hasSum ht'
    rw [zero_add] at hs
    refine HasSum.tsum_eq ?_
    convert hs using 1
    funext n
    rw [hq_def, FormalMultilinearSeries.ofScalars_apply_eq, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring

private lemma real_analytic_on_sphere_extends_locally {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (sphere 0 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) :
    ∃ s > (0 : ℝ), ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball z₀ s) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, z ∈ ball z₀ s → F z = f z := by
  have h_norm : ‖z₀‖ = 1 := by simpa using hz₀
  have h_z_ne_zero_3 : z₀ ≠ 0 := by rintro rfl; simp at h_norm
  have embed_extended_into_augmented : AnalyticAt ℝ (fun t : ℝ => z₀ * exp ((t : ℂ) * I)) 0 := by
    have h1 : AnalyticAt ℝ (fun t : ℝ => (t : ℂ)) 0 := Complex.ofRealCLM.analyticAt 0
    have h2 : AnalyticAt ℂ (fun w : ℂ => z₀ * exp (w * I)) ((0 : ℝ) : ℂ) :=
      analyticAt_const.mul ((analyticAt_id.mul analyticAt_const).cexp)
    exact h2.restrictScalars.comp h1
  have hg : AnalyticAt ℝ (fun t : ℝ => f (z₀ * exp ((t : ℂ) * I))) 0 := by
    have : AnalyticAt ℝ f (z₀ * exp (((0 : ℝ) : ℂ) * I)) := by simpa using hf z₀ hz₀
    exact AnalyticAt.comp (g := f) (f := fun t : ℝ => z₀ * exp ((t : ℂ) * I)) this embed_extended_into_augmented
  obtain ⟨ρ, hρ, G, hG, h_thousand_le⟩ := real_analytic_extends_to_complex hg
  have hcont : ContinuousAt (fun z => -I * log (z / z₀)) z₀ := by
    have : z₀ / z₀ ∈ slitPlane := by rw [div_self h_z_ne_zero_3]; exact one_mem_slitPlane
    exact continuousAt_const.mul (ContinuousAt.comp (g := Complex.log) (f := fun z => z / z₀) (continuousAt_clog this)
      (continuousAt_id.div_const _))
  obtain ⟨s₁, hs₁, continuity_witness⟩ := Metric.continuousAt_iff.1 hcont ρ hρ
  have h_j_bound_4 : ∀ z ∈ ball z₀ (min s₁ 1), z / z₀ ∈ slitPlane ∧ -I * log (z / z₀) ∈ ball 0 ρ := by
    intro z hz
    rw [mem_ball] at hz
    refine ⟨?_, ?_⟩
    · have h1 : ‖z / z₀ - 1‖ < 1 := by
        rw [div_sub_one h_z_ne_zero_3, norm_div, h_norm, div_one, ← dist_eq_norm]
        exact lt_of_lt_of_le hz (min_le_right _ _)
      have := mem_slitPlane_of_norm_lt_one (z := z / z₀ - 1) h1
      simpa using this
    · have := continuity_witness (lt_of_lt_of_le hz (min_le_left _ _))
      rw [div_self h_z_ne_zero_3, Complex.log_one, mul_zero] at this
      rwa [mem_ball]
  refine ⟨min s₁ 1, lt_min hs₁ one_pos, fun z => G (-I * log (z / z₀)), fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h_j_bound_4 z hz
    have hl : AnalyticAt ℂ (fun z => Complex.log (z / z₀)) z :=
      AnalyticAt.comp (g := Complex.log) (f := fun z => z / z₀) (analyticAt_clog h1) analyticAt_id.div_const
    have opaque_X_property_from_group_data : AnalyticAt ℂ (fun z => -I * Complex.log (z / z₀)) z := analyticAt_const.mul hl
    exact AnalyticAt.comp (g := G) (f := fun z => -I * Complex.log (z / z₀)) (hG _ h2) opaque_X_property_from_group_data
  · intro z hz hzb
    obtain ⟨-, h2⟩ := h_j_bound_4 z hzb
    have h_z_eq_neg_sum : ‖z‖ = 1 := by simpa using hz
    have hwn : ‖z / z₀‖ = 1 := by rw [norm_div, h_z_eq_neg_sum, h_norm, div_one]
    have pair_fst_arg : -I * log (z / z₀) = ((z / z₀).arg : ℂ) := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, h_z_eq_neg_sum, h_norm]
    rw [pair_fst_arg, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h2
    show G (-I * log (z / z₀)) = f z
    rw [pair_fst_arg, h_thousand_le _ h2]
    have := Complex.norm_mul_exp_arg_mul_I (z / z₀)
    rw [hwn, Complex.ofReal_one, one_mul] at this
    rw [this, mul_div_cancel₀ _ h_z_ne_zero_3]

private lemma sphere_is_accumulation_point {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ᶠ w in 𝓝[≠] z, w ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm] at hz
  have norm_nonneg_z : z ≠ 0 := by rintro rfl; simp at hz
  rw [Filter.frequently_iff]
  intro S hS
  obtain ⟨u, hu, hzu, hsub⟩ := mem_nhdsWithin.1 hS
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu z hzu
  set t : ℝ := min (ε / 2) 1 with ht
  have height_of_finite_family_nonneg : 0 < t := by positivity
  have flat_subproperty_from_valuation_separation : t ≤ 1 := min_le_right _ _
  have h_mem_ioo : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨z * exp (t * I), hsub ⟨hball ?_, ?_⟩, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    calc ‖z * exp (t * I) - z‖ = ‖exp (t * I) - 1‖ := by
          rw [← mul_sub_one, norm_mul, hz, one_mul]
      _ ≤ ‖t‖ := by
          have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
          rwa [mul_comm] at this
      _ < ε := by rw [Real.norm_of_nonneg height_of_finite_family_nonneg.le]; exact h_mem_ioo
  · simp only [mem_compl_iff, mem_singleton_iff]
    intro h
    have h1 : exp (t * I) = 1 := mul_left_cancel₀ norm_nonneg_z (h.trans (mul_one z).symm)
    have h2 := Complex.exp_ofReal_mul_I_im t
    rw [h1, Complex.one_im] at h2
    have h3 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi height_of_finite_family_nonneg (by linarith [Real.pi_gt_three])
    linarith
  · rw [mem_sphere_zero_iff_norm, norm_mul, hz, one_mul, Complex.norm_exp_ofReal_mul_I]

private lemma local_analytic_extension_on_set {f : ℂ → ℂ} {K : Set ℂ}
    (hK : ∀ z ∈ K, ∃ᶠ w in 𝓝[≠] z, w ∈ K)
    (hloc : ∀ z₀ ∈ K, ∃ s > (0 : ℝ), ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball z₀ s) ∧
      ∀ z ∈ K, z ∈ ball z₀ s → F z = f z) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F U ∧ ∀ z ∈ K, F z = f z := by
  classical
  choose! s hs F hF hFf using hloc
  have aux : ∀ z₁ ∈ K, ∀ z₂ ∈ K, s z₁ ≤ s z₂ → ∀ w, w ∈ ball z₁ (s z₁ / 4) →
      w ∈ ball z₂ (s z₂ / 4) → F z₁ w = F z₂ w := by
    intro z₁ h₁ z₂ h₂ hle w hw₁ hw₂
    have hs₁ := hs z₁ h₁
    have union_subset_2 : ball z₁ (s z₁ / 4) ⊆ ball z₁ (s z₁) := ball_subset_ball (by linarith)
    have h_ball_subset_4 : ball z₁ (s z₁ / 4) ⊆ ball z₂ (s z₂) := by
      intro y hy
      rw [mem_ball] at hy hw₁ hw₂ ⊢
      calc dist y z₂ ≤ dist y z₁ + dist z₁ w + dist w z₂ := dist_triangle4 _ _ _ _
        _ < s z₂ := by rw [dist_comm z₁ w]; linarith
    have hc : z₁ ∈ ball z₁ (s z₁ / 4) := mem_ball_self (by linarith)
    have heq : EqOn (F z₁) (F z₂) (ball z₁ (s z₁ / 4)) := by
      apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq ((hF z₁ h₁).mono union_subset_2)
        ((hF z₂ h₂).mono h_ball_subset_4) (convex_ball _ _).isPreconnected hc
      have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ y in 𝓝[≠] z₁, y ∈ ball z₁ (s z₁ / 4) :=
        eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.mem_nhds hc)
      refine ((hK z₁ h₁).and_eventually aeval_homogeneous_scaling_independence_valuation).mono ?_
      rintro y ⟨y_hyp, hy⟩
      rw [hFf z₁ h₁ y y_hyp (union_subset_2 hy), hFf z₂ h₂ y y_hyp (h_ball_subset_4 hy)]
    exact heq hw₁
  have key : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ∀ w, w ∈ ball z₁ (s z₁ / 4) → w ∈ ball z₂ (s z₂ / 4) →
      F z₁ w = F z₂ w := by
    intro z₁ h₁ z₂ h₂ w hw₁ hw₂
    rcases le_total (s z₁) (s z₂) with h | h
    · exact aux z₁ h₁ z₂ h₂ h w hw₁ hw₂
    · exact (aux z₂ h₂ z₁ h₁ h w hw₂ hw₁).symm
  set U := ⋃ z₀ ∈ K, ball z₀ (s z₀ / 4) with hU
  have cover_by_balls : ∀ z ∈ U, ∃ z₀ ∈ K, z ∈ ball z₀ (s z₀ / 4) := by
    intro z hz
    simpa only [hU, mem_iUnion, exists_prop] using hz
  choose! c h_alg_map_in_e hcz using cover_by_balls
  have hKU : K ⊆ U := fun z hz => mem_biUnion hz (mem_ball_self (by linarith [hs z hz]))
  refine ⟨U, isOpen_biUnion fun z₀ _ => isOpen_ball, hKU, fun z => F (c z) z, ?_, ?_⟩
  · intro z hz
    have h_cz := hcz z hz
    have hloc : F (c z) =ᶠ[𝓝 z] fun y => F (c y) y := by
      filter_upwards [isOpen_ball.mem_nhds h_cz] with y hy
      have hyU : y ∈ U := mem_biUnion (h_alg_map_in_e z hz) hy
      exact key _ (h_alg_map_in_e z hz) _ (h_alg_map_in_e y hyU) y hy (hcz y hyU)
    have ball_subset_5 : ball (c z) (s (c z) / 4) ⊆ ball (c z) (s (c z)) :=
      ball_subset_ball (by linarith [hs _ (h_alg_map_in_e z hz)])
    exact ((hF _ (h_alg_map_in_e z hz)) z (ball_subset_5 h_cz)).congr hloc
  · intro z hz
    have h_mem_u := hKU hz
    exact hFf _ (h_alg_map_in_e z h_mem_u) z hz (ball_subset_ball (by linarith [hs _ (h_alg_map_in_e z h_mem_u)]) (hcz z h_mem_u))

private lemma open_set_contains_annulus {U : Set ℂ} (hU : IsOpen U)
    (hsub : sphere (0 : ℂ) 1 ⊆ U) :
    ∃ r R : ℝ, 0 < r ∧ r < 1 ∧ 1 < R ∧ ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ U := by
  obtain ⟨δ, hδ, h_cthickening_subset⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hU hsub
  set ε := min δ (1 / 2) with hε
  have hε0 : 0 < ε := by positivity
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  refine ⟨1 - ε, 1 + ε, by linarith, by linarith, by linarith, fun z h1 h2 => h_cthickening_subset ?_⟩
  have hn : 0 < ‖z‖ := by linarith
  apply Metric.mem_cthickening_of_dist_le z ((‖z‖⁻¹ : ℝ) • z) δ
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn,
      inv_mul_cancel₀ hn.ne']
  · have hd : dist z ((‖z‖⁻¹ : ℝ) • z) = |‖z‖ - 1| := by
      rw [dist_eq_norm, ← one_smul ℝ z, smul_smul, mul_one, ← sub_smul, one_smul, norm_smul,
        Real.norm_eq_abs]
      rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn]
      congr 1
      field_simp
    rw [hd, abs_le]
    constructor <;> linarith

private lemma contour_integral_inversion (g : ℂ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∮ ζ in C(0, ρ), g ζ) = ∮ η in C(0, ρ⁻¹), (η⁻¹) ^ 2 • g η⁻¹ := by
  simp only [circleIntegral, deriv_circleMap]
  set h : ℝ → ℂ := fun θ => (circleMap 0 ρ θ * I) • g (circleMap 0 ρ θ) with hh
  have hper : Function.Periodic h (2 * π) := fun θ => by
    simp only [hh, periodic_circleMap 0 ρ θ]
  have hinv : ∀ θ : ℝ, circleMap 0 ρ⁻¹ θ = (circleMap 0 ρ (-θ))⁻¹ := by
    intro θ
    simp only [circleMap, zero_add, ofReal_inv, ofReal_neg, neg_mul, Complex.exp_neg, mul_inv, inv_inv]
  have kernel_nonzero : ∀ θ : ℝ, circleMap 0 ρ (-θ) ≠ 0 := fun θ => circleMap_ne_center hρ.ne'
  have key : ∀ θ : ℝ, (circleMap 0 ρ⁻¹ θ * I) • ((circleMap 0 ρ⁻¹ θ)⁻¹ ^ 2 • g (circleMap 0 ρ⁻¹ θ)⁻¹)
      = h (-θ) := by
    intro θ
    rw [hinv, inv_inv, hh]
    simp only [smul_eq_mul]
    field_simp [kernel_nonzero θ]
  simp_rw [key]
  rw [intervalIntegral.integral_comp_neg, neg_zero]
  have := hper.intervalIntegral_add_eq (-(2 * π)) 0
  rw [neg_add_cancel, zero_add] at this
  exact this.symm

private lemma cauchy_integral_formula_annulus {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (h_radius_bound_2 : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ U) {z : ℂ} (hz₁ : r < ‖z‖) (hz₂ : ‖z‖ < R) :
    (2 * π * I : ℂ) • F z =
      (∮ ζ in C(0, R), (ζ - z)⁻¹ • F ζ) - ∮ ζ in C(0, r), (ζ - z)⁻¹ • F ζ := by
  have r_nonneg : 0 < R := hr.trans hrR
  have h_mem_u : z ∈ U := h_radius_bound_2 z hz₁.le hz₂.le
  have d_hyp : DifferentiableOn ℂ (dslope F z) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h_mem_u)).2 hF.differentiableOn
  have h_log_height_bound_17 : DifferentiableOn ℂ (fun ζ => ζ • dslope F z ζ) U := differentiableOn_id.smul d_hyp
  have hsub : closedBall (0 : ℂ) R \ ball 0 r ⊆ U := fun w hw => by
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hw
    exact h_radius_bound_2 w hw.2 hw.1
  have cauchy_seq_f_zero := Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hrR.le (f := fun ζ => ζ • dslope F z ζ) Set.countable_empty (h_log_height_bound_17.continuousOn.mono hsub)
    (fun w hw => h_log_height_bound_17.differentiableAt (hU.mem_nhds (hsub ⟨ball_subset_closedBall hw.1.1,
      fun h => hw.1.2 (ball_subset_closedBall h)⟩)))
  have h_contour_integral_eq : ∀ ρ > (0 : ℝ), (∮ ζ in C(0, ρ), (ζ - 0)⁻¹ • (ζ • dslope F z ζ)) =
      ∮ ζ in C(0, ρ), dslope F z ζ := by
    intro ρ hρ
    apply circleIntegral.integral_congr hρ.le
    intro ζ hζ
    have zeta_nonneg : ζ ≠ 0 := ne_of_mem_sphere hζ hρ.ne'
    simp only [sub_zero, smul_eq_mul]
    field_simp
  rw [h_contour_integral_eq R r_nonneg, h_contour_integral_eq r hr] at cauchy_seq_f_zero
  have hds : ∀ ρ > (0 : ℝ), ρ ≠ ‖z‖ → sphere (0 : ℂ) ρ ⊆ U → (∮ ζ in C(0, ρ), dslope F z ζ) =
      (∮ ζ in C(0, ρ), (ζ - z)⁻¹ • F ζ) - (∮ ζ in C(0, ρ), (ζ - z)⁻¹) • F z := by
    intro ρ hρ norm_lt_rho h_rho_prop_2
    have kernel_nonzero : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ ≠ z := fun ζ hζ h => norm_lt_rho (by
      rw [← h]; exact (mem_sphere_zero_iff_norm.1 hζ).symm)
    have hinv : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere 0 ρ) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => sub_ne_zero.2 (kernel_nonzero ζ hζ)
    have h1 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • F ζ) 0 ρ :=
      (hinv.smul (hF.continuousOn.mono h_rho_prop_2)).circleIntegrable hρ.le
    have h2 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • F z) 0 ρ :=
      (hinv.smul continuousOn_const).circleIntegrable hρ.le
    rw [← circleIntegral.integral_smul_const, ← circleIntegral.integral_sub h1 h2]
    apply circleIntegral.integral_congr hρ.le
    intro ζ hζ
    simp only [dslope_of_ne _ (kernel_nonzero ζ hζ), slope_def_module, smul_sub]
  have h_sphere_bound : ∀ ρ, r ≤ ρ → ρ ≤ R → sphere (0 : ℂ) ρ ⊆ U := fun ρ h1 h2 w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    exact h_radius_bound_2 w (hw ▸ h1) (hw ▸ h2)
  rw [hds R r_nonneg hz₂.ne' (h_sphere_bound R hrR.le le_rfl), hds r hr hz₁.ne (h_sphere_bound r le_rfl hrR.le),
    circleIntegral.integral_sub_inv_of_mem_ball (by rwa [mem_ball_zero_iff])] at cauchy_seq_f_zero
  have house_zero_eq_zero_house_function_and_theta_polynomials : (∮ ζ in C(0, r), (ζ - z)⁻¹) = 0 := by
    have hnz : ∀ ζ ∈ closedBall (0 : ℂ) r, ζ - z ≠ 0 := fun ζ hζ h => by
      rw [sub_eq_zero] at h
      rw [h, mem_closedBall_zero_iff] at hζ
      linarith
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ hnz)
      (fun ζ hζ => (differentiableAt_id.sub_const z).inv (hnz ζ (ball_subset_closedBall hζ.1)))
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, zero_smul, sub_zero] at cauchy_seq_f_zero
  rw [← cauchy_seq_f_zero]
  abel

theorem kaehler_differential_main_result_holds : analytic_real_to_complex_decomposition := by
  intro f hf
  obtain ⟨U, hUo, hKU, F, h_main_20, hFf⟩ := local_analytic_extension_on_set (K := sphere (0 : ℂ) 1)
    (f := f) (fun z hz => sphere_is_accumulation_point hz) (fun z₀ hz₀ => real_analytic_on_sphere_extends_locally hf hz₀)
  obtain ⟨r, R, hr0, hr1, hR1, h_radius_bound_2⟩ := open_set_contains_annulus hUo hKU
  have hFc : ContinuousOn F U := h_main_20.continuousOn
  have h_ev_eq_2 : CircleIntegrable F 0 R := by
    refine ContinuousOn.circleIntegrable (by linarith) (hFc.mono fun z hz => h_radius_bound_2 z ?_ ?_) <;>
      · rw [mem_sphere_zero_iff_norm] at hz; linarith
  have h_cont_inv : ContinuousOn (fun η => F η⁻¹) (sphere 0 r⁻¹) := by
    intro η hη
    rw [mem_sphere_zero_iff_norm] at hη
    have h_cc_nonzero : η ≠ 0 := norm_ne_zero_iff.1 (by rw [hη]; positivity)
    have hmem : η⁻¹ ∈ U := h_radius_bound_2 _ (by rw [norm_inv, hη, inv_inv]) (by rw [norm_inv, hη, inv_inv]; linarith)
    exact ((hFc.continuousAt (hUo.mem_nhds hmem)).comp (continuousAt_inv₀ h_cc_nonzero)).continuousWithinAt
  have hri : CircleIntegrable (fun η => F η⁻¹) 0 r⁻¹ := h_cont_inv.circleIntegrable (by positivity)
  have hint : ∀ w : ℂ, ‖w‖ ≠ r⁻¹ → CircleIntegrable (fun η => (η - w)⁻¹ • F η⁻¹) 0 r⁻¹ := by
    intro w hw
    have h1 : ContinuousOn (fun η : ℂ => (η - w)⁻¹) (sphere 0 r⁻¹) := by
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun η hη => sub_ne_zero.2 ?_
      rintro rfl
      rw [mem_sphere_zero_iff_norm] at hη
      exact hw hη
    exact ContinuousOn.circleIntegrable (by positivity) (h1.smul h_cont_inv)
  have hA := hasFPowerSeriesOn_cauchy_integral (R := (⟨R, by linarith⟩ : NNReal)) h_ev_eq_2 (by exact_mod_cast (by linarith : (0:ℝ) < R))
  have hC := hasFPowerSeriesOn_cauchy_integral (R := (⟨r⁻¹, by positivity⟩ : NNReal)) hri (by exact_mod_cast (by positivity : (0:ℝ) < r⁻¹))
  set a : ℂ → ℂ := fun w => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, R), (ζ - w)⁻¹ • F ζ with ha
  set c : ℂ → ℂ := fun w => (2 * π * I : ℂ)⁻¹ • ∮ η in C(0, r⁻¹), (η - w)⁻¹ • F η⁻¹ with hc
  have hmem : ∀ (ρ : NNReal) (w : ℂ), w ∈ ball (0 : ℂ) (ρ : ℝ) → w ∈ eball (0 : ℂ) (ρ : ENNReal) :=
    fun ρ w hw => by rwa [Metric.eball_coe]
  have degree_upper_bound : ∀ w ∈ ball (0 : ℂ) r⁻¹, AnalyticAt ℂ c w := fun w hw =>
    hC.analyticAt_of_mem (hmem ⟨r⁻¹, by positivity⟩ w hw)
  refine ⟨a, fun w => conj (c (conj w) - c 0), ?_, ?_, ?_⟩
  · intro z hz
    apply hA.analyticAt_of_mem
    apply hmem ⟨R, by linarith⟩ z
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    show ‖z‖ < R
    linarith
  · have hd : DifferentiableOn ℂ (fun w => conj (c (conj w) - c 0)) (ball 0 r⁻¹) := by
      intro w hw
      have hw' : conj w ∈ ball (0 : ℂ) r⁻¹ := by
        rw [mem_ball_zero_iff] at hw ⊢; rwa [Complex.norm_conj]
      have h1 : DifferentiableAt ℂ (fun u => c u - c 0) (conj w) :=
        (degree_upper_bound _ hw').differentiableAt.sub_const _
      have h2 := h1.conj_conj
      rw [Complex.conj_conj] at h2
      exact h2.differentiableWithinAt
    intro z hz
    apply hd.analyticAt (isOpen_ball.mem_nhds _)
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt hz (one_lt_inv₀ hr0 |>.2 hr1)
  · intro z hz
    have coordinate_satisfies_H : ‖z‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hz
    have norm_nonneg_z : z ≠ 0 := by rintro rfl; simp at coordinate_satisfies_H
    have hcz : conj z = z⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, coordinate_satisfies_H]; simp
    have h_rprime_le_card : 1 < r⁻¹ := (one_lt_inv₀ hr0).2 hr1
    have log_bound := cauchy_integral_formula_annulus hUo h_main_20 hr0 (by linarith) h_radius_bound_2
      (z := z) (by linarith) (by linarith)
    rw [contour_integral_inversion _ hr0] at log_bound
    have hsplit : (∮ η in C(0, r⁻¹), (η⁻¹) ^ 2 • ((η⁻¹ - z)⁻¹ • F η⁻¹)) =
        (∮ η in C(0, r⁻¹), (η - 0)⁻¹ • F η⁻¹) - ∮ η in C(0, r⁻¹), (η - conj z)⁻¹ • F η⁻¹ := by
      rw [← circleIntegral.integral_sub (hint 0 (by rw [norm_zero]; positivity))
        (hint (conj z) (by rw [Complex.norm_conj, coordinate_satisfies_H]; exact h_rprime_le_card.ne))]
      apply circleIntegral.integral_congr (by positivity)
      intro η hη
      rw [mem_sphere_zero_iff_norm] at hη
      have h_cc_nonzero : η ≠ 0 := norm_ne_zero_iff.1 (by rw [hη]; positivity)
      have h_eta_minus_inv_ne_zero : η - z⁻¹ ≠ 0 := by
        rw [sub_ne_zero]; rintro rfl
        rw [norm_inv, coordinate_satisfies_H, inv_one] at hη
        exact h_rprime_le_card.ne hη
      have eta_inv_ne_zero : η⁻¹ - z ≠ 0 := by
        intro h; apply h_eta_minus_inv_ne_zero; rw [sub_eq_zero] at h ⊢; rw [← h, inv_inv]
      have h3 : 1 - η * z ≠ 0 := by
        rw [show 1 - η * z = -z * (η - z⁻¹) by field_simp; ring]
        exact mul_ne_zero (neg_ne_zero.2 norm_nonneg_z) h_eta_minus_inv_ne_zero
      have key : (η⁻¹) ^ 2 * (η⁻¹ - z)⁻¹ = η⁻¹ - (η - z⁻¹)⁻¹ := by
        have e1 : η⁻¹ - z = (1 - η * z) / η := by field_simp
        have e2 : η - z⁻¹ = -(1 - η * z) / z := by field_simp; ring
        rw [e1, e2, inv_div, inv_div]
        field_simp
        ring
      simp only [smul_eq_mul, sub_zero, hcz]
      rw [← mul_assoc, key, sub_mul]
    rw [hsplit] at log_bound
    rw [← hFf z hz]
    show F z = a z + conj (conj (c (conj z) - c 0))
    rw [Complex.conj_conj]
    have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
    calc F z = (2 * π * I : ℂ)⁻¹ • ((2 * π * I : ℂ) • F z) := by
          rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
      _ = a z + (c (conj z) - c 0) := by
          rw [log_bound]; simp only [ha, hc, smul_eq_mul]; ring

end bounded_height_framework_2.main_multivariable_approximation
