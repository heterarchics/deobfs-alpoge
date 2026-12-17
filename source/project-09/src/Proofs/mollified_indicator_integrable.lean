import Proofs.mollified_kernel_props

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.mollified_indicator_integrability
open bounded_height_framework.main_multivariable_approximation.mollified_kernel
variable {n : ℕ}

private theorem integrable_on_indicator_compact {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {u : complex_vector_main_multivariable_approximation n → ℂ}
    (hu : LocallyIntegrableOn u Ω) {K : Set (complex_vector_main_multivariable_approximation n)} (hK : IsCompact K) (tsupport_subset_x : K ⊆ Ω) :
    IntegrableOn (Ω.indicator u) K := by
  rw [IntegrableOn, integrable_indicator_iff sym_implies.measurableSet, IntegrableOn,
    Measure.restrict_restrict sym_implies.measurableSet, inter_eq_right.2 tsupport_subset_x]
  exact hu.integrableOn_compact_subset tsupport_subset_x hK

private theorem aestrongly_measurable_indicator {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {u : complex_vector_main_multivariable_approximation n → ℂ}
    (hu : LocallyIntegrableOn u Ω) : AEStronglyMeasurable (Ω.indicator u) volume :=
  (aestronglyMeasurable_indicator_iff sym_implies.measurableSet).2 hu.aestronglyMeasurable

theorem integrable_mollified_indicator {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : radial_mollifier ρ) {Ω : Set (complex_vector_main_multivariable_approximation n)}
    (sym_implies : IsOpen Ω) {u : complex_vector_main_multivariable_approximation n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s) {y : complex_vector_main_multivariable_approximation n}
    (hy : closedBall y s ⊆ Ω) : Integrable fun x => mollified_kernel_2 ρ s y x • Ω.indicator u x := by
  have hK := (integrable_on_indicator_compact sym_implies hu (isCompact_closedBall y s) hy).continuousOn_smul
    ((mollified_kernel_continuous hρ s).comp (Continuous.prodMk_right y)).continuousOn (isCompact_closedBall y s)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hK
  intro x hx
  by_contra hxb
  rw [mem_closedBall, not_le] at hxb
  exact hx (by simp [mollified_kernel_compact_support hρ hs hxb.le])

theorem fubini_mollified_indicator {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : radial_mollifier ρ) {Ω : Set (complex_vector_main_multivariable_approximation n)}
    (sym_implies : IsOpen Ω) {u : complex_vector_main_multivariable_approximation n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s)
    {φ : complex_vector_main_multivariable_approximation n → ℝ} (hφ : Continuous φ) (phi_comp_i_eq_s : HasCompactSupport φ) (h_thickening_subset_2 : cthickening s (tsupport φ) ⊆ Ω) :
    ∫ z, φ z • mollified_function_mollified_kernel ρ s (Ω.indicator u) z =
      ∫ x, (∫ z, φ z * mollified_kernel_2 ρ s z x) • Ω.indicator u x := by
  set K := tsupport φ
  set L := cthickening s K
  have hL : IsCompact L := phi_comp_i_eq_s.isCompact.cthickening
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support phi_comp_i_eq_s
  obtain ⟨C, hC⟩ := mollified_kernel_bounded hρ s
  have hg : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (integrable_on_indicator_compact sym_implies hu hL h_thickening_subset_2)).norm
  have hf : Integrable (K.indicator fun _ => M * C) :=
    (integrable_indicator_iff phi_comp_i_eq_s.isCompact.measurableSet).2
      (integrableOn_const phi_comp_i_eq_s.isCompact.measure_lt_top.ne)
  have hint : Integrable (Function.uncurry fun z x => (φ z * mollified_kernel_2 ρ s z x) • Ω.indicator u x)
      (volume.prod volume) := by
    refine (hf.mul_prod hg).mono' ?_ (Eventually.of_forall fun p => ?_)
    · show AEStronglyMeasurable (fun p : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation n =>
        (φ p.1 * mollified_kernel_2 ρ s p.1 p.2) • Ω.indicator u p.2) (volume.prod volume)
      exact (((hφ.comp continuous_fst).mul (mollified_kernel_continuous hρ s)).aestronglyMeasurable).smul
        (aestrongly_measurable_indicator sym_implies hu).comp_snd
    · obtain ⟨z, x⟩ := p
      simp only [Function.uncurry_apply_pair]
      by_cases hz : z ∈ K
      · by_cases hx : dist x z < s
        · have hxL : x ∈ L := mem_cthickening_of_dist_le x z s K hz hx.le
          have h0 : 0 ≤ mollified_kernel_2 ρ s z x := mollified_kernel_nonneg hρ s z x
          rw [indicator_of_mem hz, indicator_of_mem hxL, norm_smul, norm_mul, Real.norm_of_nonneg h0]
          gcongr
          · exact (norm_nonneg _).trans (hM z)
          · exact hM z
          · exact hC z x
        · rw [mollified_kernel_compact_support hρ hs (not_lt.1 hx)]
          simp only [mul_zero, zero_smul, norm_zero]
          have omega1_relation : 0 ≤ M := (norm_nonneg _).trans (hM z)
          have valuation_compat_3 : 0 ≤ C := (mollified_kernel_nonneg hρ s z z).trans (hC z z)
          exact mul_nonneg (indicator_nonneg (fun _ _ => mul_nonneg omega1_relation valuation_compat_3) _) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hz]
        simp only [zero_mul, zero_smul, norm_zero]
        rw [indicator_of_notMem hz, zero_mul]
  calc ∫ z, φ z • mollified_function_mollified_kernel ρ s (Ω.indicator u) z
        = ∫ z, ∫ x, (φ z * mollified_kernel_2 ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [mollified_function_mollified_kernel, ← integral_smul, smul_smul]
    _ = ∫ x, ∫ z, (φ z * mollified_kernel_2 ρ s z x) • Ω.indicator u x := integral_integral_swap hint
    _ = ∫ x, (∫ z, φ z * mollified_kernel_2 ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          exact integral_smul_const _ _

private theorem real_differentiable_implies_complex {g : complex_vector_main_multivariable_approximation n → ℂ} {L : complex_vector_main_multivariable_approximation n →L[ℝ] ℂ}
    {y : complex_vector_main_multivariable_approximation n} (hg : HasFDerivAt g L y) (hL : ∀ j, L (I • standard_basis_vector_main_multivariable_approximation j) = I * L (standard_basis_vector_main_multivariable_approximation j)) :
    DifferentiableAt ℂ g y := by
  let L' : complex_vector_main_multivariable_approximation n →L[ℂ] ℂ := ∑ j, L (standard_basis_vector_main_multivariable_approximation j) • ContinuousLinearMap.proj j
  have h_fderiv_dot : ∀ v : complex_vector_main_multivariable_approximation n, L v = ∑ j, v j * L (standard_basis_vector_main_multivariable_approximation j) := by
    intro v
    have boolean_component_weight : v = ∑ j, ((v j).re • standard_basis_vector_main_multivariable_approximation j + (v j).im • (I • standard_basis_vector_main_multivariable_approximation j)) := by
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, standard_basis_vector_main_multivariable_approximation]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    conv_lhs => rw [boolean_component_weight]
    simp only [map_sum, map_add, map_smul, hL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im (v j)]
    ring
  have hres : L'.restrictScalars ℝ = L := by
    ext v
    simp [L', h_fderiv_dot v, mul_comm]
  exact (hasFDerivAt_of_restrictScalars ℝ hg hres).differentiableAt

theorem mollified_indicator_complex_differentiable {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : radial_mollifier ρ) {Ω : Set (complex_vector_main_multivariable_approximation n)}
    (sym_implies : IsOpen Ω) {u : complex_vector_main_multivariable_approximation n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h_weighted_integral_zero : ∀ θ, compact_support_test_function Ω θ → ∀ j, ∫ y in Ω, u y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) = 0) {s : ℝ} (hs : 0 < s)
    {y : complex_vector_main_multivariable_approximation n} (hy : closedBall y s ⊆ Ω) : DifferentiableAt ℂ (mollified_function_mollified_kernel ρ s (Ω.indicator u)) y := by
  obtain ⟨δ, hδ, h_cthickening_subset_2⟩ := (isCompact_closedBall y s).exists_cthickening_subset_open sym_implies hy
  rw [cthickening_closedBall hδ.le hs.le] at h_cthickening_subset_2
  set L := closedBall y (δ + s) with hessian_def
  have hL : IsCompact L := isCompact_closedBall y _
  have term_njhypt : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  have h_rho_cond : Differentiable ℝ ρ := hρ.1.differentiable (by simp)
  have h_teichmuller_mem : Continuous (fderiv ℝ ρ) := hρ.1.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := h_teichmuller_mem.bounded_above_of_compact_support (term_njhypt.fderiv (𝕜 := ℝ))
  set c : ℝ := (s ^ (2 * n))⁻¹ with hc
  set D : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n →L[ℝ] ℝ := fun w x =>
    c • (fderiv ℝ ρ (s⁻¹ • (x - w))).comp (s⁻¹ • ContinuousLinearMap.id ℝ (complex_vector_main_multivariable_approximation n)) with hD
  have rep_zero_witness : ∀ w x, HasFDerivAt (fun x => mollified_kernel_2 ρ s w x) (D w x) x := by
    intro w x
    exact ((h_rho_cond _).hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const w).const_smul s⁻¹)).const_mul c
  have h_denominator_bound : ∀ w x, HasFDerivAt (fun w => mollified_kernel_2 ρ s w x) (-D w x) w := by
    intro w x
    have := ((h_rho_cond _).hasFDerivAt.comp w (((hasFDerivAt_id w).const_sub x).const_smul s⁻¹)).const_mul c
    convert this using 1
    · ext v
      rfl
    · ext v
      simp [hD, Pi.smul_apply]
  have h_dist_zero : ∀ w x, s ≤ dist x w → D w x = 0 := by
    intro w x hwx
    have hnot : s⁻¹ • (x - w) ∉ tsupport ρ := by
      intro hmem
      have h1 := hρ.2.2.1 hmem
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), ← dist_eq_norm] at h1
      have : 1 ≤ s⁻¹ * dist x w := by
        rw [le_inv_mul_iff₀ hs]
        simpa using hwx
      linarith
    have : fderiv ℝ ρ (s⁻¹ • (x - w)) = 0 :=
      Function.notMem_support.1 fun h => hnot (support_fderiv_subset ℝ h)
    simp [hD, this]
  set evaluation_construction_data : ℝ := |c| * (B * |s⁻¹|)
  have h_obtain_mid : ∀ w x, ‖D w x‖ ≤ evaluation_construction_data := by
    intro w x
    simp only [hD]
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (hB _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have m_log_q_le_k : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (integrable_on_indicator_compact sym_implies hu hL h_cthickening_subset_2)).norm
  have hum := aestrongly_measurable_indicator sym_implies hu
  have hdc_2 : ∀ w, Continuous fun x => D w x := by
    intro w
    exact ((h_teichmuller_mem.comp ((continuous_id.sub continuous_const).const_smul s⁻¹)).clm_comp
      continuous_const).const_smul c
  set F' : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n →L[ℝ] ℂ := fun w x => (-D w x).smulRight (Ω.indicator u x)
  have h_ae_strongly_meas_2 : ∀ w, AEStronglyMeasurable (F' w) volume := by
    intro w
    have hg : Continuous (Function.uncurry fun (A : complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) (z : ℂ) => A.smulRight z) :=
      (ContinuousLinearMap.smulRightL ℝ (complex_vector_main_multivariable_approximation n) ℂ).continuous₂
    exact hg.comp_aestronglyMeasurable₂ (hdc_2 w).neg.aestronglyMeasurable hum
  have hbound : ∀ x, ∀ w ∈ ball y δ, ‖F' w x‖ ≤ evaluation_construction_data * ‖L.indicator (Ω.indicator u) x‖ := by
    intro x w hw
    simp only [F', ContinuousLinearMap.norm_smulRight_apply, norm_neg]
    by_cases hx : dist x w < s
    · have hxL : x ∈ L := by
        rw [hessian_def, mem_closedBall]
        rw [mem_ball] at hw
        linarith [dist_triangle x w y]
      rw [indicator_of_mem hxL]
      gcongr
      exact h_obtain_mid w x
    · rw [h_dist_zero w x (not_lt.1 hx), norm_zero, zero_mul]
      exact mul_nonneg ((norm_nonneg _).trans (h_obtain_mid w x)) (norm_nonneg _)
  have f_prime_integrable : Integrable (F' y) :=
    (m_log_q_le_k.const_mul evaluation_construction_data).mono' (h_ae_strongly_meas_2 y)
      (Eventually.of_forall fun x => hbound x y (mem_ball_self hδ))
  have hderiv : HasFDerivAt (mollified_function_mollified_kernel ρ s (Ω.indicator u)) (∫ x, F' y x) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y hδ)
      (Eventually.of_forall fun w => ?_) (integrable_mollified_indicator hρ sym_implies hu hs hy)
      (h_ae_strongly_meas_2 y) (Eventually.of_forall hbound) (m_log_q_le_k.const_mul evaluation_construction_data)
      (Eventually.of_forall fun x w _ => (h_denominator_bound w x).smul_const _)
    exact ((mollified_kernel_continuous hρ s).comp (Continuous.prodMk_right w)).aestronglyMeasurable.smul hum
  refine real_differentiable_implies_complex hderiv fun j => ?_
  set θ : complex_vector_main_multivariable_approximation n → ℂ := fun x => ((mollified_kernel_2 ρ s y x : ℝ) : ℂ) with hθ
  have hfd : ∀ x, fderiv ℝ θ x = Complex.ofRealCLM.comp (D y x) := fun x =>
    (Complex.ofRealCLM.hasFDerivAt.comp x (rep_zero_witness y x)).fderiv
  have hsupp : tsupport θ ⊆ closedBall y s := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra hxb
    rw [mem_closedBall, not_le] at hxb
    exact hx (by simp [hθ, mollified_kernel_compact_support hρ hs hxb.le])
  have h_subsolution : compact_support_test_function Ω θ := by
    refine ⟨?_, IsCompact.of_isClosed_subset (isCompact_closedBall y s) (isClosed_tsupport θ) hsupp,
      hsupp.trans hy⟩
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (hρ.1.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)))
  have hw := h_weighted_integral_zero θ h_subsolution j
  rw [← integral_indicator sym_implies.measurableSet] at hw
  simp_rw [indicator_mul_left, complex_holomorphic_derivative, hfd] at hw
  have hav : ∀ v, Integrable fun x => Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    refine (f_prime_integrable.apply_continuousLinearMap v).neg.congr (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have h_fderiv_dot : ∀ v, (∫ x, F' y x) v = -∫ x, Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    rw [ContinuousLinearMap.integral_apply f_prime_integrable, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have hsplit : (fun x => Ω.indicator u x *
      (((Complex.ofRealCLM.comp (D y x)) (standard_basis_vector_main_multivariable_approximation j) + I * (Complex.ofRealCLM.comp (D y x)) (I • standard_basis_vector_main_multivariable_approximation j)) / 2)) =
      fun x => (1 / 2 : ℂ) * (Ω.indicator u x * ((D y x (standard_basis_vector_main_multivariable_approximation j) : ℝ) : ℂ)) +
        (I / 2) * (Ω.indicator u x * ((D y x (I • standard_basis_vector_main_multivariable_approximation j) : ℝ) : ℂ)) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    ring
  rw [hsplit, integral_add ((hav _).const_mul _) ((hav _).const_mul _), integral_const_mul,
    integral_const_mul] at hw
  rw [h_fderiv_dot, h_fderiv_dot]
  linear_combination (2 * I) * hw - (∫ x, Ω.indicator u x * ((D y x (I • standard_basis_vector_main_multivariable_approximation j) : ℝ) : ℂ)) * Complex.I_sq

end bounded_height_framework.main_multivariable_approximation.mollified_indicator_integrability
