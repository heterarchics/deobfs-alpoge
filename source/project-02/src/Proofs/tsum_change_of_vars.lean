import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



namespace change_of_variables_measurable

open MeasureTheory Set
open scoped ENNReal

lemma smul_right_restrict_det_eq_norm_sq (a : ℂ) :
    (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ : ℂ →L[ℝ] ℂ)).det
      = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq]

lemma has_deriv_at_implies_has_fderiv_within {f : ℂ → ℂ} {a z : ℂ} (M : Set ℂ) (h : HasDerivAt f a z) :
    HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ : ℂ →L[ℝ] ℂ) M z :=
  (h.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

lemma tsum_ite_eq_on_inj_on {M : Set ℂ} {g : ℂ → ℂ} (hg : InjOn g M) (c : ℂ → ℝ≥0∞) {x : ℂ}
    (hx : x ∈ M) : ∑' z : M, (if g z = g x then c z else 0) = c x := by
  rw [tsum_eq_single ⟨x, hx⟩]
  · simp
  · intro z hz
    rw [ite_eq_right_iff]
    intro h
    exact absurd (Subtype.ext (hg z.2 hx h)) hz

lemma tsum_ite_eq_outside_image_zero {M : Set ℂ} (g : ℂ → ℂ) (c : ℂ → ℝ≥0∞) {U : ℂ} (hU : U ∉ g '' M) :
    ∑' z : M, (if g z = U then c z else 0) = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun z => ?_
  rw [ite_eq_right_iff]
  exact fun h => absurd ⟨z, z.2, h⟩ hU

lemma tsum_ite_eq_equals_extend {M : Set ℂ} {g : ℂ → ℂ} (hg : InjOn g M) (c : ℂ → ℝ≥0∞) :
    (fun U => ∑' z : M, (if g z = U then c z else 0)) =
      Function.extend (fun z : M => g z) (fun z : M => c z) 0 := by
  funext U
  by_cases hU : U ∈ g '' M
  · obtain ⟨x, hx, rfl⟩ := hU
    rw [tsum_ite_eq_on_inj_on hg c hx]
    have hinj : Function.Injective (fun z : M => g z) :=
      fun a b h => Subtype.ext (hg a.2 b.2 h)
    exact (hinj.extend_apply (fun z : M => c z) 0 ⟨x, hx⟩).symm
  · rw [tsum_ite_eq_outside_image_zero g c hU, Function.extend_apply']
    · rfl
    · rintro ⟨z, hz⟩
      exact hU ⟨z, z.2, hz⟩

lemma aemeasurable_tsum_ite_eq {M : Set ℂ} (hM : MeasurableSet M) {f f' : ℂ → ℂ}
    (hinj : InjOn f M) (hd : ∀ z ∈ M, HasDerivAt f (f' z) z) (c : ℂ → ℝ≥0∞)
    (hc : Measurable fun z : M => c z) :
    AEMeasurable (fun U => ∑' z : M, (if f z = U then c z else 0)) volume := by
  rw [tsum_ite_eq_equals_extend hinj c]
  have hE := measurableEmbedding_of_fderivWithin hM (fun z hz => has_deriv_at_implies_has_fderiv_within M (hd z hz)) hinj
  exact (hE.measurable_extend hc measurable_const).aemeasurable

lemma lintegral_tsum_ite_eq_change_of_vars {M : Set ℂ} (hM : MeasurableSet M) {f f' : ℂ → ℂ} (k : ℂ → ℝ≥0∞)
    (hinj : InjOn f M) (hd : ∀ z ∈ M, HasDerivAt f (f' z) z) :
    ∫⁻ U, ∑' z : M, (if f z = U then k z else 0) =
      ∫⁻ T, ∑' z : M, (if (z : ℂ) = T then k z * ‖f' z‖ₑ ^ 2 else 0) := by
  have hf' : ∀ x ∈ M, HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (f' x)).restrictScalars ℝ
        : ℂ →L[ℝ] ℂ) M x := fun x hx => has_deriv_at_implies_has_fderiv_within M (hd x hx)
  have hI := measurable_image_of_fderivWithin hM hf' hinj
  have h1 : (fun U => ∑' z : M, (if f z = U then k z else 0)) =
      (f '' M).indicator (fun U => ∑' z : M, (if f z = U then k z else 0)) := by
    funext U
    by_cases hU : U ∈ f '' M
    · rw [indicator_of_mem hU]
    · rw [indicator_of_notMem hU, tsum_ite_eq_outside_image_zero f k hU]
  have h2 : (fun T => ∑' z : M, (if (z : ℂ) = T then k z * ‖f' z‖ₑ ^ 2 else 0)) =
      M.indicator (fun T => ∑' z : M, (if (z : ℂ) = T then k z * ‖f' z‖ₑ ^ 2 else 0)) := by
    funext T
    by_cases hT : T ∈ M
    · rw [indicator_of_mem hT]
    · rw [indicator_of_notMem hT]
      exact tsum_ite_eq_outside_image_zero (fun z : ℂ => z) (fun z => k z * ‖f' z‖ₑ ^ 2) (by simpa using hT)
  rw [h1, h2, lintegral_indicator hI, lintegral_indicator hM,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hM hf' hinj]
  refine setLIntegral_congr_fun hM fun x hx => ?_
  have h3 := tsum_ite_eq_on_inj_on (g := fun z : ℂ => z) (fun a _ b _ h => h) (fun z => k z * ‖f' z‖ₑ ^ 2) hx
  beta_reduce at h3
  rw [tsum_ite_eq_on_inj_on hinj k hx, h3, smul_right_restrict_det_eq_norm_sq, abs_of_nonneg
    (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]

lemma tsum_sigma_equiv_reindex {E : Type*} {M : ℕ → Set ℂ} (e : E ≃ Σ n, M n) (a : E → ℂ) (w : E → ℝ≥0∞)
    (T : ℂ) : ∑' χ : {χ // a χ = T}, w χ.1 =
      ∑' n, ∑' z : M n, (if a (e.symm ⟨n, z⟩) = T then w (e.symm ⟨n, z⟩) else 0) := by
  have h1 : ∑' χ : {χ // a χ = T}, w χ.1 = ∑' χ, {χ | a χ = T}.indicator w χ :=
    tsum_subtype {χ | a χ = T} w
  rw [h1, ← e.symm.tsum_eq, ENNReal.tsum_sigma']
  rfl

lemma pow_unit_sub_eq_sub (x : ℝ≥0∞) {m : ℕ} (hm : 0 < m) : (x ^ m) ^ (2 / m : ℝ) = x ^ 2 := by
  rw [← ENNReal.rpow_natCast x m, ← ENNReal.rpow_mul]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have : (m : ℝ) * (2 / m) = ((2 : ℕ) : ℝ) := by field_simp; norm_num
  rw [this, ENNReal.rpow_natCast]

end change_of_variables_measurable

theorem change_of_variables_measurable : algebraic_independence_implies_lindelof_scaling := by
  intro _ hS F K _ _ _ _ hK σ m t u s d hm ht hD
  by_cases hd : d = 0
  · subst hd
    have hD' : KaehlerDifferential.D F K (u + t) = (1 : K) • KaehlerDifferential.D F K t := by
      rw [map_add, hD, zero_smul, zero_add, one_smul]
    obtain ⟨M, f, f', h, e, h_power_ineq_2, he⟩ := hS F K hK σ t (u + t) s 1 ht one_ne_zero hD'
    have hR : lindelof_integral σ m (s * 0 ^ m) t = 0 := by
      have h2 : (0 : ℝ) < 2 / m := by
        have : (0 : ℝ) < m := by exact_mod_cast hm
        positivity
      simp [lindelof_integral, zero_pow hm.ne', ENNReal.zero_rpow_of_pos h2]
    rw [hR]
    have hN : MeasureTheory.volume (⋃ n, (fun z => f n z - z) '' M n) = 0 := by
      refine MeasureTheory.measure_iUnion_null fun n => ?_
      refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
        MeasureTheory.volume
        (f' := fun z => ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (f' n z - 1)).restrictScalars ℝ : ℂ →L[ℝ] ℂ))
        (fun z hz => change_of_variables_measurable.has_deriv_at_implies_has_fderiv_within _
          (((h_power_ineq_2 n).2.2.2.2 z hz).sub (hasDerivAt_id' z))) ?_
      intro z hz
      have h1 : f' n z = 1 := by
        have := (he (e.symm ⟨n, ⟨z, hz⟩⟩)).2.2.1
        rw [e.apply_symm_apply] at this
        simpa using this.symm
      rw [change_of_variables_measurable.smul_right_restrict_det_eq_norm_sq, h1, sub_self, norm_zero]
      norm_num
    unfold lindelof_integral
    rw [MeasureTheory.lintegral_congr_ae (g := fun _ => 0), MeasureTheory.lintegral_zero]
    filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 hN] with U hU
    refine ENNReal.tsum_eq_zero.2 fun χ => absurd ?_ hU
    obtain ⟨χ, rfl⟩ := χ
    have hχ := he χ
    refine Set.mem_iUnion.2 ⟨(e χ).1, _, (e χ).2.2, ?_⟩
    show f (e χ).1 (e χ).2 - (e χ).2 = χ.1 u
    rw [← hχ.2.1, ← hχ.1, map_add]
    ring
  · obtain ⟨M, f, f', h, e, h_power_ineq_2, he⟩ := hS F K hK σ t u s d ht hd hD
    have hr : (0 : ℝ) ≤ 2 / m := by positivity
    have key : ∀ n (z : M n), (e.symm ⟨n, z⟩).1 t = z ∧ (e.symm ⟨n, z⟩).1 u = f n z ∧
        (e.symm ⟨n, z⟩).1 d = f' n z ∧ (e.symm ⟨n, z⟩).1 s = h n z := by
      intro n z
      have := he (e.symm ⟨n, z⟩)
      rwa [e.apply_symm_apply] at this
    unfold lindelof_integral
    have hL : ∀ U, ∑' χ : {χ : padic_norm_bounds K σ // χ.1 u = U}, ‖χ.1.1 s‖ₑ ^ (2 / m : ℝ) =
        ∑' n, ∑' z : M n, (if f n z = U then ‖h n z‖ₑ ^ (2 / m : ℝ) else 0) := by
      intro U
      refine (change_of_variables_measurable.tsum_sigma_equiv_reindex e (fun χ => χ.1 u)
        (fun χ => ‖χ.1 s‖ₑ ^ (2 / m : ℝ)) U).trans ?_
      refine tsum_congr fun n => tsum_congr fun z => ?_
      simp only [(key n z).2.1, (key n z).2.2.2]
    have hR : ∀ T, ∑' χ : {χ : padic_norm_bounds K σ // χ.1 t = T}, ‖χ.1.1 (s * d ^ m)‖ₑ ^ (2 / m : ℝ) =
        ∑' n, ∑' z : M n, (if (z : ℂ) = T then ‖h n z‖ₑ ^ (2 / m : ℝ) * ‖f' n z‖ₑ ^ 2 else 0) := by
      intro T
      refine (change_of_variables_measurable.tsum_sigma_equiv_reindex e (fun χ => χ.1 t)
        (fun χ => ‖χ.1 (s * d ^ m)‖ₑ ^ (2 / m : ℝ)) T).trans ?_
      refine tsum_congr fun n => tsum_congr fun z => ?_
      simp only [map_mul, map_pow, (key n z).1, (key n z).2.2.1, (key n z).2.2.2, enorm_mul,
        enorm_pow, ENNReal.mul_rpow_of_nonneg _ _ hr, change_of_variables_measurable.pow_unit_sub_eq_sub _ hm]
    have mul_height_exp_bound_algebraic_dependence_transfer_3 : ∀ n, Measurable fun z : M n => ‖h n z‖ₑ ^ (2 / m : ℝ) := fun n =>
      (ENNReal.continuous_rpow_const.comp
        (continuous_enorm.comp (h_power_ineq_2 n).2.2.1.domRestrict)).measurable
    have coeff_lift_surjective : ∀ n, Measurable fun z : M n => ‖f' n z‖ₑ ^ 2 := fun n =>
      (continuous_enorm.comp (h_power_ineq_2 n).2.2.2.1.domRestrict).measurable.pow_const 2
    have false_paired_element_from_galois : ∀ n, AEMeasurable (fun U => ∑' z : M n,
        (if f n z = U then ‖h n z‖ₑ ^ (2 / m : ℝ) else 0)) MeasureTheory.volume := fun n =>
      change_of_variables_measurable.aemeasurable_tsum_ite_eq (h_power_ineq_2 n).1 (h_power_ineq_2 n).2.1 (h_power_ineq_2 n).2.2.2.2
        (fun z => ‖h n z‖ₑ ^ (2 / m : ℝ)) (mul_height_exp_bound_algebraic_dependence_transfer_3 n)
    have complexity_ratio : ∀ n, AEMeasurable (fun T => ∑' z : M n,
        (if (z : ℂ) = T then ‖h n z‖ₑ ^ (2 / m : ℝ) * ‖f' n z‖ₑ ^ 2 else 0))
        MeasureTheory.volume := fun n =>
      change_of_variables_measurable.aemeasurable_tsum_ite_eq (f := fun z => z) (f' := fun _ => 1) (h_power_ineq_2 n).1
        (fun _ _ _ _ h => h) (fun z _ => hasDerivAt_id' z)
        (fun z => ‖h n z‖ₑ ^ (2 / m : ℝ) * ‖f' n z‖ₑ ^ 2) ((mul_height_exp_bound_algebraic_dependence_transfer_3 n).mul (coeff_lift_surjective n))
    rw [MeasureTheory.lintegral_congr hL, MeasureTheory.lintegral_congr hR,
      MeasureTheory.lintegral_tsum false_paired_element_from_galois, MeasureTheory.lintegral_tsum complexity_ratio]
    exact tsum_congr fun n =>
      change_of_variables_measurable.lintegral_tsum_ite_eq_change_of_vars (h_power_ineq_2 n).1 (fun z => ‖h n z‖ₑ ^ (2 / m : ℝ)) (h_power_ineq_2 n).2.1
        (h_power_ineq_2 n).2.2.2.2

end bounded_height_framework.smooth_proper_integral_curve
