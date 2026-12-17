import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace holomorphic_change_of_variables

open MeasureTheory Set Module IntermediateField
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

lemma measurable_fiber_sum {M : Set ℂ} (hM : MeasurableSet M) {f f' : ℂ → ℂ}
    (hinj : InjOn f M) (hd : ∀ z ∈ M, HasDerivAt f (f' z) z) (c : ℂ → ℝ≥0∞)
    (hc : Measurable fun z : M => c z) :
    Measurable (fun U => ∑' z : M, (if f z = U then c z else 0)) := by
  rw [tsum_ite_eq_equals_extend hinj c]
  have hE := measurableEmbedding_of_fderivWithin hM (fun z hz => has_deriv_at_implies_has_fderiv_within M (hd z hz)) hinj
  exact hE.measurable_extend hc measurable_const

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

lemma transcendental_kahler_differential {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hK : purely_transcendental F K) (hsep : conjecture_main_properties) {t u d : K} (ht : Transcendental F t)
    (hd : d ≠ 0) (hD : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t) :
    Transcendental F u := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hfin, -, hbij⟩ := hsep F K hK.1
  have := hfin t ht
  have : Algebra.IsSeparable F⟮t⟯ K := Algebra.IsSeparable.of_integral F⟮t⟯ K
  have height_one_spectrum_of_maximal : transcendental_separable_field_extension_valuation F t := ⟨ht, inferInstance⟩
  have h_diff_det : KaehlerDifferential.D F K t ≠ 0 := by
    intro h0
    have h1 := (hbij t height_one_spectrum_of_maximal).1 (a₁ := 1) (a₂ := 0) (by simp [h0])
    exact one_ne_zero h1
  intro halg
  apply h_diff_det
  have hint := halg.isIntegral
  have h_minpoly_sep : (minpoly F u).Separable := (minpoly.irreducible hint).separable
  have h1 : KaehlerDifferential.D F K u = 0 := by
    have h := (KaehlerDifferential.D F K).map_aeval (minpoly F u) u
    rw [minpoly.aeval, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (h_minpoly_sep.aeval_derivative_ne_zero (minpoly.aeval F u))
  rw [h1] at hD
  exact (smul_eq_zero.mp hD.symm).resolve_left hd

lemma char_poly_eval_bound {F K : Type} [Field F] [Field K] [Algebra F K] (σ : F →+* ℂ) (u : K)
    [FiniteDimensional F⟮u⟯ K] (U : ℂ) :
    ENat.card {χ : padic_norm_bounds K σ // χ.1 u = U} ≤ finrank F⟮u⟯ K := by
  rcases isEmpty_or_nonempty {χ : padic_norm_bounds K σ // χ.1 u = U} with hS | hS
  · rw [(ENat.card_eq_zero_iff_empty _).mpr hS]
    exact bot_le
  obtain ⟨χ₀⟩ := hS
  let _ : Algebra F ℂ := σ.toAlgebra
  let toF : padic_norm_bounds K σ → (K →ₐ[F] ℂ) := fun χ =>
    { toRingHom := χ.1, commutes' := fun c => (RingHom.congr_fun χ.2 c :) }
  have hres : ∀ χ : {χ : padic_norm_bounds K σ // χ.1 u = U},
      (toF χ.1).comp (IsScalarTower.toAlgHom F F⟮u⟯ K) =
        (toF χ₀.1).comp (IsScalarTower.toAlgHom F F⟮u⟯ K) := by
    intro χ
    refine IntermediateField.algHom_ext_of_eq_adjoin F (S := F⟮u⟯) (s := {u}) rfl ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp [toF, χ.2, χ₀.2]
  let _ : Algebra F⟮u⟯ ℂ := (χ₀.1.1.comp (algebraMap F⟮u⟯ K)).toAlgebra
  let G : {χ : padic_norm_bounds K σ // χ.1 u = U} → (K →ₐ[F⟮u⟯] ℂ) := fun χ =>
    { toRingHom := χ.1.1, commutes' := fun x =>
        (congrArg (fun g : F⟮u⟯ →ₐ[F] ℂ => g x) (hres χ) :) }
  have hG : Function.Injective G := by
    intro a b h
    refine Subtype.ext (Subtype.ext (RingHom.ext fun x => ?_))
    exact congrArg (fun g : K →ₐ[F⟮u⟯] ℂ => g x) h
  have : Finite (K →ₐ[F⟮u⟯] ℂ) := by
    have h1 := cardinalMk_algHom_le_rank F⟮u⟯ K ℂ
    have h2 : Cardinal.lift.{0} (Module.rank F⟮u⟯ K) < Cardinal.aleph0 :=
      Cardinal.lift_lt_aleph0.mpr (Module.rank_lt_aleph0 F⟮u⟯ K)
    exact Cardinal.mk_lt_aleph0_iff.mp (lt_of_le_of_lt h1 h2)
  have : Finite {χ : padic_norm_bounds K σ // χ.1 u = U} := Finite.of_injective G hG
  rw [ENat.card_eq_coe_natCard]
  exact_mod_cast (Nat.card_le_card_of_injective G hG).trans (card_algHom_le_finrank F⟮u⟯ K ℂ)

end holomorphic_change_of_variables

theorem holomorphic_change_of_variables : base_hypothesis_implies_conclusion_d := by
  intro g F K _ _ _ _ hK σ t u d φ f ht hd hD hφ hf
  obtain ⟨M, f₁, f', h, e, h_power_ineq_2, he⟩ := g.analytic_solution_set F K hK σ t u d d ht hd hD
  have key : ∀ n (z : M n), (e.symm ⟨n, z⟩).1 t = z ∧ (e.symm ⟨n, z⟩).1 u = f₁ n z ∧
      (e.symm ⟨n, z⟩).1 d = f' n z := by
    intro n z
    have := he (e.symm ⟨n, z⟩)
    rw [e.apply_symm_apply] at this
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  have h_exists_24 : f = fun T => ∑' n, ∑' z : M n,
      (if (z : ℂ) = T then ‖f' n z‖ₑ ^ 2 * φ (f₁ n z) else 0) := by
    funext T
    rw [hf T]
    refine (holomorphic_change_of_variables.tsum_sigma_equiv_reindex e (fun χ => χ.1 t)
      (fun χ => ‖χ.1 d‖ₑ ^ 2 * φ (χ.1 u)) T).trans ?_
    refine tsum_congr fun n => tsum_congr fun z => ?_
    simp only [(key n z).1, (key n z).2.1, (key n z).2.2]
  have co_intertwining : ∀ n, ContinuousOn (f₁ n) (M n) := fun n z hz =>
    ((h_power_ineq_2 n).2.2.2.2 z hz).continuousAt.continuousWithinAt
  have hc : ∀ n, Continuous fun z : M n => f₁ n z := fun n => (co_intertwining n).domRestrict
  have int_matrix_to_complex_matrix : ∀ n, Measurable fun z : M n => ‖f' n z‖ₑ ^ 2 * φ (f₁ n z) := fun n =>
    ((continuous_enorm.comp (h_power_ineq_2 n).2.2.2.1.domRestrict).measurable.pow_const 2).mul
      (hφ.comp (hc n).measurable)
  have h_not_row_op_closed : ∀ n, Measurable fun z : M n => φ (f₁ n z) := fun n => hφ.comp (hc n).measurable
  have nonconstant_ideal : ∀ n, Measurable fun T => ∑' z : M n,
      (if (z : ℂ) = T then ‖f' n z‖ₑ ^ 2 * φ (f₁ n z) else 0) := fun n =>
    holomorphic_change_of_variables.measurable_fiber_sum (f := fun z => z) (f' := fun _ => 1) (h_power_ineq_2 n).1
      (fun _ _ _ _ h => h) (fun z _ => hasDerivAt_id' z)
      (fun z => ‖f' n z‖ₑ ^ 2 * φ (f₁ n z)) (int_matrix_to_complex_matrix n)
  have mU : ∀ n, Measurable fun U => ∑' z : M n,
      (if f₁ n z = U then φ (f₁ n z) else 0) := fun n =>
    holomorphic_change_of_variables.measurable_fiber_sum (h_power_ineq_2 n).1 (h_power_ineq_2 n).2.1 (h_power_ineq_2 n).2.2.2.2
      (fun z => φ (f₁ n z)) (h_not_row_op_closed n)
  refine ⟨h_exists_24 ▸ Measurable.tsum nonconstant_ideal, ?_⟩
  have hs : ∀ n, ∫⁻ T, ∑' z : M n,
      (if (z : ℂ) = T then ‖f' n z‖ₑ ^ 2 * φ (f₁ n z) else 0) =
        ∫⁻ U, ∑' z : M n, (if f₁ n z = U then φ (f₁ n z) else 0) := by
    intro n
    rw [holomorphic_change_of_variables.lintegral_tsum_ite_eq_change_of_vars (h_power_ineq_2 n).1 (fun z => φ (f₁ n z)) (h_power_ineq_2 n).2.1 (h_power_ineq_2 n).2.2.2.2]
    refine MeasureTheory.lintegral_congr fun T => tsum_congr fun z => ?_
    rw [mul_comm]
  have hu := holomorphic_change_of_variables.transcendental_kahler_differential hK g.conjecture_main_props ht hd hD
  have : FiniteDimensional (IntermediateField.adjoin F {u}) K := (g.conjecture_main_props F K hK.1).1 u hu
  rw [h_exists_24, MeasureTheory.lintegral_tsum fun n => (nonconstant_ideal n).aemeasurable, tsum_congr hs,
    ← MeasureTheory.lintegral_tsum fun n => (mU n).aemeasurable,
    ← MeasureTheory.lintegral_const_mul _ hφ]
  refine MeasureTheory.lintegral_mono fun U => ?_
  have h1 : ∑' n, ∑' z : M n, (if f₁ n z = U then φ (f₁ n z) else 0) =
      ∑' χ : {χ : padic_norm_bounds K σ // χ.1 u = U}, φ U := by
    refine Eq.trans ?_ (holomorphic_change_of_variables.tsum_sigma_equiv_reindex e (fun χ => χ.1 u) (fun _ => φ U) U).symm
    refine tsum_congr fun n => tsum_congr fun z => ?_
    simp only [(key n z).2.1]
    split_ifs with hz
    · rw [hz]
    · rfl
  rw [h1, ENNReal.tsum_const]
  gcongr
  have h2 := holomorphic_change_of_variables.char_poly_eval_bound σ u U
  rw [← ENat.toENNReal_coe]
  exact ENat.toENNReal_le.mpr h2

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
