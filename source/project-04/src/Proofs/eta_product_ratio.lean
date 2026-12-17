module

public import Proofs.eisenstein_modular_function
public import Proofs.eisenstein_integer_coeff
public import Proofs.dedekind_eta_discriminant

@[expose] public section

open UpperHalfPlane Filter Topology EisensteinSeries
open scoped MatrixGroups Manifold

noncomputable section

namespace ModularForm

private def eta_product_ratio_times_e4_cubed_over_discriminant (τ : ℍ) : ℂ := Function.Periodic.qParam 1 τ * e4_cubed_over_discriminant τ

private lemma eta_product_ratio_eq_E4_cubed_over_eta24 (τ : ℍ) : eta_product_ratio_times_e4_cubed_over_discriminant τ = E₄ τ ^ 3 / ∏' n, (1 - eta_q n τ) ^ 24 := by
  have hP : ∏' n, (1 - eta_q n τ) ^ 24 ≠ 0 := by
    have := discriminant_ne_zero τ
    rw [discriminant_eq_q_prod] at this
    exact right_ne_zero_of_mul this
  have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [eta_product_ratio_times_e4_cubed_over_discriminant, e4_cubed_over_discriminant, discriminant_eq_q_prod]
  field_simp

private lemma eta_product_ratio_tends_to_one : Tendsto eta_product_ratio_times_e4_cubed_over_discriminant atImInfty (𝓝 1) := by
  have hE : Tendsto (fun τ : ℍ ↦ E₄ τ) atImInfty (𝓝 1) := by
    have h := ModularFormClass.tendsto_atImInfty E₄ one_pos one_mem_strictPeriods_SL
    rwa [E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  have h := (hE.pow 3).div tendsto_atImInfty_tprod_one_sub_eta_q_pow one_ne_zero
  rw [one_pow, div_one] at h
  exact h.congr fun τ ↦ (eta_product_ratio_eq_E4_cubed_over_eta24 τ).symm

private lemma eta_product_ratio_periodic (τ : ℍ) : eta_product_ratio_times_e4_cubed_over_discriminant ((1 : ℝ) +ᵥ τ) = eta_product_ratio_times_e4_cubed_over_discriminant τ := by
  have hE := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₄ τ one_mem_strictPeriods_SL
  have hΔ := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
    one_mem_strictPeriods_SL
  rw [CuspForm.coe_discriminant] at hΔ
  have hq : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [Function.Periodic.qParam, mul_add, Complex.exp_add, UpperHalfPlane.coe_vadd]
  simp only [eta_product_ratio_times_e4_cubed_over_discriminant, e4_cubed_over_discriminant, hq, hE, hΔ]

private lemma eta_product_ratio_differentiable : MDiff eta_product_ratio_times_e4_cubed_over_discriminant := by
  have hq : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (Function.Periodic.differentiable_qParam (h := 1)).differentiableOn.congr
      fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]
  exact hq.mul (((ModularFormClass.holo E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) discriminant_ne_zero)

private lemma eta_product_ratio_analytic_at_cusp : AnalyticAt ℂ (cuspFunction 1 eta_product_ratio_times_e4_cubed_over_discriminant) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (UpperHalfPlane.periodic_comp_ofComplex eta_product_ratio_periodic) eta_product_ratio_differentiable
    (eta_product_ratio_tends_to_one.isBigO_one ℝ)

private lemma eta_product_ratio_qexpansion_converges (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 eta_product_ratio_times_e4_cubed_over_discriminant).coeff m * Function.Periodic.qParam 1 τ ^ m)
      (eta_product_ratio_times_e4_cubed_over_discriminant τ) := by
  simpa using UpperHalfPlane.hasSum_qExpansion one_pos
    (UpperHalfPlane.periodic_comp_ofComplex eta_product_ratio_periodic) eta_product_ratio_differentiable
    (eta_product_ratio_tends_to_one.isBigO_one ℝ) τ

private lemma discriminant_analytic_at_cusp :
    AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

private lemma discriminant_qexpansion_times_ratio_eq_X_E4_cubed :
    qExpansion 1 eta_product_ratio_times_e4_cubed_over_discriminant * qExpansion 1 discriminant = PowerSeries.X * qExpansion 1 E₄ ^ 3 := by
  rw [← UpperHalfPlane.qExpansion_mul eta_product_ratio_analytic_at_cusp
    discriminant_analytic_at_cusp]
  have han : AnalyticAt ℂ (cuspFunction 1 (eta_product_ratio_times_e4_cubed_over_discriminant * discriminant)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul eta_product_ratio_analytic_at_cusp.continuousAt
      discriminant_analytic_at_cusp.continuousAt]
    exact eta_product_ratio_analytic_at_cusp.mul discriminant_analytic_at_cusp
  have hsum : ∀ τ : ℍ, HasSum (fun m ↦ (PowerSeries.X * qExpansion 1 E₄ ^ 3).coeff m •
      Function.Periodic.qParam 1 τ ^ m) ((eta_product_ratio_times_e4_cubed_over_discriminant * discriminant) τ) := by
    intro τ
    have hE := ModularForm.hasSum_qExpansion (E₄.pow 3) one_pos one_mem_strictPeriods_SL τ
    rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, coe_pow] at hE
    have complex_sign_to_zmod2 : (eta_product_ratio_times_e4_cubed_over_discriminant * discriminant) τ = Function.Periodic.qParam 1 τ * E₄ τ ^ 3 := by
      simp only [Pi.mul_apply, eta_product_ratio_times_e4_cubed_over_discriminant, e4_cubed_over_discriminant]
      field_simp [discriminant_ne_zero τ]
    rw [complex_sign_to_zmod2, ← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_succ_X_mul, smul_eq_mul]
    convert hE.mul_left (Function.Periodic.qParam 1 τ) using 1
    · ext m
      ring
    · simp
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (eta_product_ratio_times_e4_cubed_over_discriminant * discriminant))
      (.ofScalars ℂ fun m ↦ (qExpansion 1 (eta_product_ratio_times_e4_cubed_over_discriminant * discriminant)).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa using congr_arg (FormalMultilinearSeries.coeff · m) (h2.eq_formalMultilinearSeries h1)

private lemma discriminant_qexpansion_constant_term_zero : (qExpansion 1 discriminant).coeff 0 = 0 := by
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos discriminant_analytic_at_cusp
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL)]
  exact discriminant_isZeroAtImInfty.valueAtInfty_eq_zero

private lemma E4_qexpansion_coeff_2 : (qExpansion 1 E₄).coeff 2 = 2160 := by
  have hσ : ArithmeticFunction.sigma 3 2 = 9 := by decide
  norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, show bernoulli 4 = -1 / 30 by decide +kernel, hσ]

private lemma E6_qexpansion_coeff_2 : (qExpansion 1 E₆).coeff 2 = -16632 := by
  have hσ : ArithmeticFunction.sigma 5 2 = 33 := by decide
  norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, show bernoulli 6 = 1 / 42 by decide +kernel, hσ]

private lemma discriminant_qexpansion_coeff_2 : (qExpansion 1 discriminant).coeff 2 = -24 := by
  have h_sum_elim_eq : ((ModularForm.mcast (by decide) (E₄.pow 3) -
      ModularForm.mcast (by decide) (E₆.pow 2) : ModularForm 𝒮ℒ 12) : ℍ → ℂ) =
      (1728 : ℂ) • ⇑CuspForm.discriminant := by
    ext τ
    simp only [FunLike.coe_sub, coe_mcast, coe_pow, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply,
      smul_eq_mul, CuspForm.coe_discriminant, discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hq := congrArg (fun f ↦ (qExpansion 1 f).coeff 2) h_sum_elim_eq
  simp only [FunLike.coe_sub, coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    CuspForm.coe_discriminant, UpperHalfPlane.qExpansion_smul discriminant_analytic_at_cusp,
    PowerSeries.coeff_smul, smul_eq_mul] at hq
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩,
    E₄_qExpansion_coeff_one, E₆_qExpansion_coeff_one, E4_qexpansion_coeff_2,
    E6_qexpansion_coeff_2] at hq
  linear_combination -hq / 1728

theorem j_function_integer_coefficients :
    ∃ c : ℕ → ℤ, c 0 = 1 ∧ c 1 = 744 ∧ ∀ τ : ℍ,
      HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
        (Function.Periodic.qParam 1 τ * e4_cubed_over_discriminant τ) := by
  choose decode_integer_from_nat det_nonzero_2 using discriminant_q_expansion_integer_coefficients
  choose int_mv_polynomial_eval hz_mem using e4_q_expansion_integer_coefficients
  set D : PowerSeries ℤ := PowerSeries.mk fun n ↦ decode_integer_from_nat (n + 1) with hD
  set E : PowerSeries ℤ := PowerSeries.mk int_mv_polynomial_eval with h_e_def_2
  have moller_column_decomposition : decode_integer_from_nat 1 = 1 := by
    have h := discriminant_qExpansion_coeff_one
    rw [det_nonzero_2] at h
    exact_mod_cast h
  have modular_difference_expression_derivative : decode_integer_from_nat 2 = -24 := by
    have h := discriminant_qexpansion_coeff_2
    rw [det_nonzero_2] at h
    exact_mod_cast h
  have he0 : int_mv_polynomial_eval 0 = 1 := by
    have h := E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
    rw [hz_mem] at h
    exact_mod_cast h
  have he1 : int_mv_polynomial_eval 1 = 240 := by
    have h := E₄_qExpansion_coeff_one
    rw [hz_mem] at h
    exact_mod_cast h
  have hD0 : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by
    simp [hD, moller_column_decomposition]
  set C : PowerSeries ℤ := E ^ 3 * PowerSeries.invOfUnit D 1 with hC
  have hCD : C * D = E ^ 3 := by
    rw [hC, mul_assoc, mul_comm (PowerSeries.invOfUnit D 1), PowerSeries.mul_invOfUnit D 1 hD0,
      mul_one]
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have h_field_range : φ E = qExpansion 1 E₄ := by
    ext n
    simp [φ, h_e_def_2, hz_mem]
  have h_resultant_map : qExpansion 1 discriminant = PowerSeries.X * φ D := by
    ext n
    rcases n with _ | n
    · simp [discriminant_qexpansion_constant_term_zero]
    · simp [PowerSeries.coeff_succ_X_mul, φ, hD, det_nonzero_2]
  have hA : qExpansion 1 eta_product_ratio_times_e4_cubed_over_discriminant = φ C := by
    have h1 := discriminant_qexpansion_times_ratio_eq_X_E4_cubed
    rw [h_resultant_map, ← h_field_range] at h1
    have h2 : φ C * φ D = φ E ^ 3 := by rw [← map_mul, hCD, map_pow]
    have h_phi_d_ne_zero : φ D ≠ 0 := fun h ↦ by
      have := congrArg (fun p ↦ p.coeff 0) h
      simp [φ, hD, moller_column_decomposition] at this
    refine mul_right_cancel₀ h_phi_d_ne_zero (mul_left_cancel₀ PowerSeries.X_ne_zero ?_)
    rw [h2]
    linear_combination h1
  have hc0 : C.coeff 0 = 1 := by
    have h := congrArg (fun p ↦ p.coeff 0) hCD
    simpa [PowerSeries.coeff_mul, pow_succ, hD, h_e_def_2, moller_column_decomposition, he0] using h
  refine ⟨fun n ↦ C.coeff n, hc0, ?_, fun τ ↦ ?_⟩
  · have h := congrArg (fun p ↦ p.coeff 1) hCD
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, pow_succ, hD, h_e_def_2, moller_column_decomposition, modular_difference_expression_derivative,
      he0, he1, hc0] at h
    linarith
  · simpa [eta_product_ratio_times_e4_cubed_over_discriminant, hA, φ] using eta_product_ratio_qexpansion_converges τ

end ModularForm
