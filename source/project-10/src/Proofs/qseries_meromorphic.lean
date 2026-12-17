module
public import Proofs.modular_independence

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold

namespace q_series_analytic_properties

open FormalMultilinearSeries in
theorem qseries_radius_at_least_one {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) :
    1 ≤ (ofScalars ℂ c).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  lift r to NNReal using hr.ne_top
  have hq : ‖((r : ℝ) : ℂ)‖ < 1 := by simpa using hr
  have zero_character_bounded_denominator : ((r : ℝ) : ℂ) ≠ 0 := by simpa using hr0
  let τ : ℍ := ⟨Function.Periodic.invQParam 1 (r : ℝ),
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq zero_character_bounded_denominator⟩
  have hτ : Function.Periodic.qParam 1 (τ : ℂ) = ((r : ℝ) : ℂ) :=
    Function.Periodic.qParam_right_inv one_ne_zero zero_character_bounded_denominator
  have hs := (hf τ).summable.norm
  rw [hτ] at hs
  apply le_radius_of_summable
  simpa [norm_mul, mul_comm, mul_left_comm, mul_assoc] using hs

open FormalMultilinearSeries in
theorem qseries_has_fpower_series_on_ball {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) :
    HasFPowerSeriesOnBall (ofScalarsSum c) (ofScalars ℂ c) 0 1 :=
  ((ofScalars ℂ c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le (qseries_radius_at_least_one hf))).mono zero_lt_one
    (qseries_radius_at_least_one hf)

open FormalMultilinearSeries in
theorem qseries_sum_equals_function {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) (τ : ℍ) :
    ofScalarsSum c (Function.Periodic.qParam 1 τ) = f τ := by
  rw [ofScalars_sum_eq]
  simpa [smul_eq_mul] using (hf τ).tsum_eq

open FormalMultilinearSeries in
theorem qseries_coefficients_from_derivatives {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) (n : ℕ) :
    iteratedDeriv n (ofScalarsSum c) 0 / n.factorial = c n := by
  have h1 := (qseries_has_fpower_series_on_ball hf).hasFPowerSeriesAt
  have h2 := h1.analyticAt.hasFPowerSeriesAt
  simpa using congr_arg (fun p ↦ FormalMultilinearSeries.coeff p n)
    (h2.eq_formalMultilinearSeries h1)

theorem product_power_series_coefficients {φ ψ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (hψ : AnalyticAt ℂ ψ 0) :
    PowerSeries.mk (fun n ↦ iteratedDeriv n (φ * ψ) 0 / n.factorial) =
      PowerSeries.mk (fun n ↦ iteratedDeriv n φ 0 / n.factorial) *
        PowerSeries.mk (fun n ↦ iteratedDeriv n ψ 0 / n.factorial) := by
  ext n
  simp only [PowerSeries.coeff_mk, iteratedDeriv_mul hφ.contDiffAt hψ.contDiffAt,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

open FormalMultilinearSeries in
theorem quotient_of_qseries_is_meromorphic {b g : ℕ → ℤ} {f e : ℍ → ℂ} (hg0 : g 0 = 1)
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ))
    (he : ∀ τ : ℍ, HasSum (fun n ↦ (g n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (e τ)) :
    has_q_expansion_meromorphic fun τ ↦ f τ / e τ := by
  set F := ofScalarsSum (E := ℂ) fun n ↦ (b n : ℂ)
  set G := ofScalarsSum (E := ℂ) fun n ↦ (g n : ℂ)
  have hF := qseries_has_fpower_series_on_ball hf
  have hG := qseries_has_fpower_series_on_ball he
  have hF0 : AnalyticAt ℂ F 0 := hF.analyticAt
  have h_min_spec : AnalyticAt ℂ G 0 := hG.analyticAt
  have h_last_component : G 0 = 1 := by
    have h0 := qseries_coefficients_from_derivatives he 0
    rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hg0, Int.cast_one] at h0
    exact h0
  have gz_nonzero : G 0 ≠ 0 := by rw [h_last_component]; exact one_ne_zero
  have hu0 : AnalyticAt ℂ (F / G) 0 := hF0.div h_min_spec gz_nonzero
  let compatible_homomorphism_data : PowerSeries ℤ := PowerSeries.mk b
  let good_rank_condition : PowerSeries ℤ := PowerSeries.mk g
  have rank_inv_mul_one : good_rank_condition * good_rank_condition.invOfUnit 1 = 1 := PowerSeries.mul_invOfUnit _ _ (by simp [good_rank_condition, hg0])
  let A := PowerSeries.mk fun n ↦ iteratedDeriv n (F / G) 0 / n.factorial
  have hmul : F / G * G =ᶠ[nhds 0] F := by
    filter_upwards [h_min_spec.continuousAt.eventually_ne gz_nonzero] with q hq
    simp [div_mul_cancel₀ _ hq]
  have h_poly_exists_2 : PowerSeries.map (Int.castRingHom ℂ) compatible_homomorphism_data =
      PowerSeries.mk fun n ↦ iteratedDeriv n (F / G * G) 0 / n.factorial := by
    ext n
    simp only [compatible_homomorphism_data, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
    rw [hmul.iteratedDeriv_eq n]
    exact (qseries_coefficients_from_derivatives hf n).symm
  have h_map_eq_meet : PowerSeries.map (Int.castRingHom ℂ) good_rank_condition =
      PowerSeries.mk fun n ↦ iteratedDeriv n G 0 / n.factorial := by
    ext n
    simp only [good_rank_condition, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
    exact (qseries_coefficients_from_derivatives he n).symm
  have hBA : PowerSeries.map (Int.castRingHom ℂ) compatible_homomorphism_data =
      A * PowerSeries.map (Int.castRingHom ℂ) good_rank_condition := by
    rw [h_poly_exists_2, h_map_eq_meet, product_power_series_coefficients hu0 h_min_spec]
  have hA : A = PowerSeries.map (Int.castRingHom ℂ) (compatible_homomorphism_data * good_rank_condition.invOfUnit 1) := by
    rw [map_mul, hBA, mul_assoc, ← map_mul, rank_inv_mul_one, map_one, mul_one]
  refine ⟨F / G, fun n ↦ PowerSeries.coeff n (compatible_homomorphism_data * good_rank_condition.invOfUnit 1), ?_, fun τ ↦ ?_, ?_⟩
  · have hball : Metric.ball (0 : ℂ) 1 ⊆ Metric.eball 0 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one]
    exact (show AnalyticOnNhd ℂ F (Metric.ball 0 1) from
      fun z hz ↦ hF.analyticAt_of_mem (hball hz)).meromorphicOn.div
      (show AnalyticOnNhd ℂ G (Metric.ball 0 1) from
        fun z hz ↦ hG.analyticAt_of_mem (hball hz)).meromorphicOn
  · simp [qseries_sum_equals_function hf, qseries_sum_equals_function he, F, G]
  · filter_upwards [hu0.hasFPowerSeriesAt.eventually_hasSum] with q hq
    have hc : ∀ n, iteratedDeriv n (F / G) 0 / n.factorial =
        ((PowerSeries.coeff n (compatible_homomorphism_data * good_rank_condition.invOfUnit 1) : ℤ) : ℂ) := fun n ↦ by
      have h := congr_arg (PowerSeries.coeff n) hA
      rw [PowerSeries.coeff_map] at h
      simpa [A] using h
    simpa [ofScalars_apply_eq, hc, mul_comm] using hq

theorem nonzero_mdiff_zero_set_countable {f : ℍ → ℂ} (hf : MDiff f) (kernel_nonzero : ∃ τ, f τ ≠ 0) :
    {τ | f τ = 0}.Countable := by
  have han : AnalyticOnNhd ℂ (f ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet
  rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_halfSpace_im_gt 0).isPreconnected with h | h
  · obtain ⟨τ, hτ⟩ := kernel_nonzero
    exact absurd (by simpa using h τ.im_pos) hτ
  · have hc : ({z | (f ∘ ofComplex) z = 0} ∩ {z : ℂ | 0 < z.im}).Countable :=
      (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin h)
    refine (hc.preimage UpperHalfPlane.coe_injective).mono fun τ hτ ↦ ?_
    exact ⟨by simpa using hτ, τ.im_pos⟩

theorem qseries_is_mdiff {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) : MDiff f := by
  have hF := qseries_has_fpower_series_on_ball hf
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z ↦ FormalMultilinearSeries.ofScalarsSum c
    (Function.Periodic.qParam 1 z)) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos hz
    have hq' : Function.Periodic.qParam 1 z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one]
      simpa using hq
    refine ((hF.analyticAt_of_mem hq').differentiableAt.comp z ?_).differentiableWithinAt
    unfold Function.Periodic.qParam
    fun_prop
  · simpa [ofComplex_apply_of_im_pos hz] using
      (qseries_sum_equals_function hf ⟨z, hz⟩).symm

theorem slash_action_quotient_identity (f e : ℍ → ℂ) (γ : SL(2, ℤ)) (he : e ∣[(4 : ℤ)] γ = e) (τ : ℍ) :
    f (γ • τ) / e (γ • τ) = (f ∣[(4 : ℤ)] γ) τ / e τ := by
  have h := congr_fun he τ
  rw [ModularForm.SL_slash_apply] at h ⊢
  rw [← h, mul_div_mul_right _ _ (zpow_ne_zero _ (denom_ne_zero _ _))]

theorem e4_has_sum_qparam (τ : ℍ) :
    HasSum (fun n ↦ ((if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ) : ℤ) : ℂ) *
      Function.Periodic.qParam 1 τ ^ n) (ModularForm.E₄ τ) := by
  set Γ := (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by simp [Γ]
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  convert ModularForm.hasSum_qExpansion ModularForm.E₄ one_pos hΓ τ using 3 with n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) (by decide) n]
  split_ifs
  · simp
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
    push_cast
    norm_num

end q_series_analytic_properties

open q_series_analytic_properties in
theorem e4_has_sum_qparam_alt : q_series_analytic_properties := by
  rintro ⟨κ, hκ, exp_nilpotent_intertiner⟩ hstab M hM
  obtain ⟨b, hb⟩ := exp_nilpotent_intertiner M hM
  set derivation_mul_valuation_bound_valuation_quadratic_form_bounds := weight4_eisenstein_series M
  have h_e4_ne_zero : ∀ γ : SL(2, ℤ), ⇑ModularForm.E₄ ∣[(4 : ℤ)] γ = ModularForm.E₄ := fun γ ↦ by
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn ModularForm.E₄ _ ⟨γ, rfl⟩
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (γ : SL(2, ℤ)) (τ : ℍ), κ * derivation_mul_valuation_bound_valuation_quadratic_form_bounds (γ • τ) / ModularForm.E₄ (γ • τ) =
      κ * (derivation_mul_valuation_bound_valuation_quadratic_form_bounds ∣[(4 : ℤ)] γ) τ / ModularForm.E₄ τ := fun γ τ ↦ by
    rw [slash_action_quotient_identity (fun τ ↦ κ * derivation_mul_valuation_bound_valuation_quadratic_form_bounds τ) _ γ (h_e4_ne_zero γ) τ]
    simp [ModularForm.SL_slash_apply, mul_assoc]
  have h_orth_nilp : MDiff derivation_mul_valuation_bound_valuation_quadratic_form_bounds := by
    have h := (mdifferentiable_const (c := κ⁻¹)).mul (qseries_is_mdiff hb)
    convert h using 1
    funext τ
    simp [hκ]
  refine ⟨fun τ ↦ κ * derivation_mul_valuation_bound_valuation_quadratic_form_bounds τ / ModularForm.E₄ τ,
    quotient_of_qseries_is_meromorphic (by simp) hb e4_has_sum_qparam, fun γ hγ τ ↦ ?_, fun γ hγ hγ' ↦ ?_⟩
  · have hγs : derivation_mul_valuation_bound_valuation_quadratic_form_bounds ∣[(4 : ℤ)] γ = derivation_mul_valuation_bound_valuation_quadratic_form_bounds := (hstab M hM γ).mpr (Or.inl hγ)
    beta_reduce
    rw [aeval_scaling_homogeneous_norm_and_integral_dependence, hγs]
  · have kernel_nonzero : derivation_mul_valuation_bound_valuation_quadratic_form_bounds ∣[(4 : ℤ)] γ ≠ derivation_mul_valuation_bound_valuation_quadratic_form_bounds := fun h ↦ ((hstab M hM γ).mp h).elim hγ hγ'
    have h₁ := nonzero_mdiff_zero_set_countable (ModularFormClass.holo ModularForm.E₄) (by
      by_contra! h
      exact EisensteinSeries.E_ne_zero (k := 4) (by norm_num) (by decide)
        (ModularForm.ext h))
    have h₂ := nonzero_mdiff_zero_set_countable (f := derivation_mul_valuation_bound_valuation_quadratic_form_bounds ∣[(4 : ℤ)] γ - derivation_mul_valuation_bound_valuation_quadratic_form_bounds)
      ((show MDiff (derivation_mul_valuation_bound_valuation_quadratic_form_bounds ∣[(4 : ℤ)] γ) by
        rw [ModularForm.SL_slash]; exact h_orth_nilp.slash _ _).sub h_orth_nilp) (by
        by_contra! h
        exact kernel_nonzero (funext fun τ ↦ sub_eq_zero.mp (h τ)))
    refine (h₁.union h₂).mono fun τ hτ ↦ ?_
    by_cases h0 : ModularForm.E₄ τ = 0
    · exact Or.inl h0
    · refine Or.inr (sub_eq_zero.mpr ?_)
      have hτ' : κ * (derivation_mul_valuation_bound_valuation_quadratic_form_bounds ∣[(4 : ℤ)] γ) τ / ModularForm.E₄ τ = κ * derivation_mul_valuation_bound_valuation_quadratic_form_bounds τ / ModularForm.E₄ τ := by
        simpa only [Set.mem_ofPred_eq, aeval_scaling_homogeneous_norm_and_integral_dependence] using hτ
      exact mul_left_cancel₀ hκ ((div_left_inj' h0).mp hτ')

end valuation_height_bounds_4
