module
public import Proofs.eisenstein_power_series_2
public import Proofs.dedekind_eta_discriminant

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Complex Real Filter Topology ModularForm
open scoped MatrixGroups Manifold

private noncomputable def qparam_over_discriminant (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 1 τ / discriminant τ

private lemma qparam_over_discriminant_eta_product (τ : ℍ) : qparam_over_discriminant τ = (∏' n, (1 - eta_q n τ) ^ 24)⁻¹ := by
  have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [qparam_over_discriminant, discriminant_eq_q_prod, div_mul_eq_div_div, div_self hq, one_div]

private lemma qparam_over_discriminant_tendsto_one : Tendsto qparam_over_discriminant atImInfty (𝓝 1) := by
  have h := tendsto_atImInfty_tprod_one_sub_eta_q_pow.inv₀ one_ne_zero
  rw [inv_one] at h
  exact h.congr fun τ ↦ (qparam_over_discriminant_eta_product τ).symm

private lemma qparam_over_discriminant_periodic (τ : ℍ) : qparam_over_discriminant ((1 : ℝ) +ᵥ τ) = qparam_over_discriminant τ := by
  have hΔ := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
    one_mem_strictPeriods_SL
  rw [CuspForm.coe_discriminant] at hΔ
  have hq : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [Function.Periodic.qParam, mul_add, Complex.exp_add, UpperHalfPlane.coe_vadd]
  simp only [qparam_over_discriminant, hq, hΔ]

private lemma qparam_over_discriminant_mdiff : MDiff qparam_over_discriminant := by
  have hq : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (Function.Periodic.differentiable_qParam (h := 1)).differentiableOn.congr
      fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]
  exact hq.div (ModularFormClass.holo CuspForm.discriminant) discriminant_ne_zero

private lemma cusp_function_analytic_at_zero_valuation_height_bounds_5 : AnalyticAt ℂ (cuspFunction 1 qparam_over_discriminant) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (UpperHalfPlane.periodic_comp_ofComplex qparam_over_discriminant_periodic) qparam_over_discriminant_mdiff
    (qparam_over_discriminant_tendsto_one.isBigO_one ℝ)

private lemma qexpansion_has_sum_at_tau (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 qparam_over_discriminant).coeff m * Function.Periodic.qParam 1 τ ^ m)
      (qparam_over_discriminant τ) := by
  simpa using UpperHalfPlane.hasSum_qExpansion one_pos
    (UpperHalfPlane.periodic_comp_ofComplex qparam_over_discriminant_periodic) qparam_over_discriminant_mdiff
    (qparam_over_discriminant_tendsto_one.isBigO_one ℝ) τ

private lemma cusp_function_discriminant_analytic_at_zero : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

private lemma qexpansion_product_equals_X :
    qExpansion 1 qparam_over_discriminant * qExpansion 1 discriminant = PowerSeries.X := by
  rw [← UpperHalfPlane.qExpansion_mul cusp_function_analytic_at_zero_valuation_height_bounds_5
    cusp_function_discriminant_analytic_at_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (qparam_over_discriminant * discriminant)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul cusp_function_analytic_at_zero_valuation_height_bounds_5.continuousAt
      cusp_function_discriminant_analytic_at_zero.continuousAt]
    exact cusp_function_analytic_at_zero_valuation_height_bounds_5.mul cusp_function_discriminant_analytic_at_zero
  have hsum : ∀ τ : ℍ, HasSum (fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) ((qparam_over_discriminant * discriminant) τ) := by
    intro τ
    have complex_sign_to_zmod2 : (qparam_over_discriminant * discriminant) τ = Function.Periodic.qParam 1 τ := by
      simp only [Pi.mul_apply, qparam_over_discriminant]
      field_simp [discriminant_ne_zero τ]
    rw [complex_sign_to_zmod2]
    convert hasSum_single (f := fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) 1 fun m hm ↦ by simp [PowerSeries.coeff_X, hm] using 1
    simp
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (qparam_over_discriminant * discriminant))
      (.ofScalars ℂ fun m ↦ (qExpansion 1 (qparam_over_discriminant * discriminant)).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa using congr_arg (FormalMultilinearSeries.coeff · m) (h2.eq_formalMultilinearSeries h1)

private lemma discriminant_qexpansion_constant_coeff_zero : (qExpansion 1 discriminant).coeff 0 = 0 := by
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos cusp_function_discriminant_analytic_at_zero
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL)]
  exact discriminant_isZeroAtImInfty.valueAtInfty_eq_zero

private lemma exists_integer_qexpansion_for : ∃ e : PowerSeries ℤ, PowerSeries.constantCoeff e = 1 ∧
    ∀ τ : ℍ, HasSum (fun m ↦ (e.coeff m : ℂ) * Function.Periodic.qParam 1 τ ^ m) (qparam_over_discriminant τ) := by
  choose decode_integer_from_nat det_nonzero_2 using discriminant_q_expansion_integer_coefficients
  set D : PowerSeries ℤ := PowerSeries.mk fun n ↦ decode_integer_from_nat (n + 1) with hD
  have moller_column_decomposition : decode_integer_from_nat 1 = 1 := by
    have h := discriminant_qExpansion_coeff_one
    rw [det_nonzero_2] at h
    exact_mod_cast h
  have hD0 : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by simp [hD, moller_column_decomposition]
  set e : PowerSeries ℤ := PowerSeries.invOfUnit D 1 with he
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have h_resultant_map : qExpansion 1 discriminant = PowerSeries.X * φ D := by
    ext n
    rcases n with _ | n
    · simp [discriminant_qexpansion_constant_coeff_zero]
    · simp [PowerSeries.coeff_succ_X_mul, φ, hD, det_nonzero_2]
  have hA : qExpansion 1 qparam_over_discriminant = φ e := by
    have h1 := qexpansion_product_equals_X
    rw [h_resultant_map] at h1
    have h_coeff_eq_10 : qExpansion 1 qparam_over_discriminant * φ D = 1 :=
      mul_left_cancel₀ PowerSeries.X_ne_zero (by linear_combination h1)
    have h2 : φ e * φ D = 1 := by
      rw [← map_mul, mul_comm, he, PowerSeries.mul_invOfUnit D 1 hD0, map_one]
    have h_phi_d_ne_zero : φ D ≠ 0 := fun h ↦ by
      have := congrArg (fun p ↦ p.coeff 0) h
      simp [φ, hD, moller_column_decomposition] at this
    exact mul_right_cancel₀ h_phi_d_ne_zero (h_coeff_eq_10.trans h2.symm)
  refine ⟨e, by simp [he], fun τ ↦ ?_⟩
  simpa [hA, φ] using qexpansion_has_sum_at_tau τ

private lemma qparam_to_the_p_identity (p : ℕ) (hp : 0 < p) (z : ℂ) :
    Function.Periodic.qParam p z ^ p = Function.Periodic.qParam 1 z := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem exists_integral_power_series_for_discriminant_inverse (p : ℕ) (hp : 0 < p) :
    ∃ d : PowerSeries ℤ, PowerSeries.constantCoeff d = 1 ∧
      has_sum_qparam_condition p p (fun τ => (ModularForm.discriminant τ)⁻¹)
        (PowerSeries.map (Int.castRingHom ℂ) d) := by
  obtain ⟨e, he0, he⟩ := exists_integer_qexpansion_for
  refine ⟨PowerSeries.mk fun n ↦ if p ∣ n then e.coeff (n / p) else 0, by simpa using he0,
    fun τ ↦ ?_⟩
  have hT := qparam_to_the_p_identity p hp τ
  have hinj : Function.Injective (fun m : ℕ ↦ p * m) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left hp h
  rw [← hinj.hasSum_iff]
  · convert he τ using 1
    · ext m
      simp [pow_mul, hT, Nat.mul_div_cancel_left _ hp]
    · rw [hT, qparam_over_discriminant, div_eq_mul_inv]
  · intro n hn
    have hnd : ¬ p ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    simp [hnd]

end valuation_height_bounds_4
