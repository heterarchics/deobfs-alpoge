import Mathlib
import Proofs.ideal_transcendence_geometry
import Proofs.germ_transcendence_foundation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open UpperHalfPlane hiding I
open Real Complex Filter Topology ModularForm
open scoped MatrixGroups ModularForm Manifold

namespace ideal_geometry_conjectures.Z.eisenstein_derivatives

noncomputable section

theorem hasDerivAt_qParam (z : ℂ) :
    HasDerivAt (Function.Periodic.qParam 1) (2 * π * I * Function.Periodic.qParam 1 z) z := by
  have h2 : HasDerivAt (fun w : ℂ => cexp (2 * π * I * w / ((1 : ℝ) : ℂ)))
      (cexp (2 * π * I * z / ((1 : ℝ) : ℂ)) * (2 * π * I * 1 / ((1 : ℝ) : ℂ))) z :=
    (((hasDerivAt_id z).const_mul (2 * π * I)).div_const _).cexp
  refine h2.congr_deriv ?_
  simp only [Function.Periodic.qParam, ofReal_one, div_one, mul_one]
  ring

theorem two_pi_I_ne_zero_2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]

theorem normalizedDeriv_eq_deriv_cusp {f : ℍ → ℂ} (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) (τ : ℍ) :
    Derivative.normalizedDerivOfComplex f τ =
      deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) * Function.Periodic.qParam 1 τ := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have heq : (f ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)] (cuspFunction 1 f ∘ Function.Periodic.qParam 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    have hw' : ((ofComplex w : ℍ) : ℂ) = w := by rw [ofComplex_apply_of_im_pos hw]
    have h1 := eq_cuspFunction (f := f) (ofComplex w) one_ne_zero hper
    rw [hw'] at h1
    exact h1.symm
  have hd := ((hdiff _ hq).hasDerivAt.comp (τ : ℂ) (hasDerivAt_qParam τ)).congr_of_eventuallyEq heq
  rw [Derivative.normalizedDerivOfComplex, hd.deriv]
  rw [show (2 * π * I)⁻¹ * (deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) *
      (2 * π * I * Function.Periodic.qParam 1 τ)) = deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) *
      Function.Periodic.qParam 1 τ * ((2 * π * I)⁻¹ * (2 * π * I)) by ring,
    inv_mul_cancel₀ two_pi_I_ne_zero_2, mul_one]

theorem cuspFunction_analytic_at_zero {f : ℍ → ℂ}
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  DifferentiableOn.analyticAt
    (fun q hq => (hdiff q (mem_ball_zero_iff.mp hq)).differentiableWithinAt)
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)

theorem normalizedDeriv_tendsto_zero {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    Tendsto (Derivative.normalizedDerivOfComplex f) atImInfty (𝓝 0) := by
  have hc : ContinuousAt (deriv (cuspFunction 1 f)) 0 :=
    (cuspFunction_analytic_at_zero hdiff).deriv.continuousAt
  have hq := qParam_tendsto_atImInfty (h := 1) one_pos
  have h3 := (hc.tendsto.comp hq).mul hq
  rw [mul_zero] at h3
  exact h3.congr (fun τ => (normalizedDeriv_eq_deriv_cusp hper hdiff τ).symm)

theorem f_tendsto_cuspValue {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    Tendsto f atImInfty (𝓝 (cuspFunction 1 f 0)) :=
  ((cuspFunction_analytic_at_zero hdiff).continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun τ => eq_cuspFunction τ one_ne_zero hper)

theorem E2_periodic_x : Function.Periodic (EisensteinSeries.E2 ∘ ofComplex) ((1 : ℝ) : ℂ) := by
  intro w
  rw [ofReal_one]
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
    rw [EisensteinSeries.E2_eq_tsum_cexp, EisensteinSeries.E2_eq_tsum_cexp]
    have h : cexp (2 * π * I * ((⟨w + 1, hw1⟩ : ℍ) : ℂ)) = cexp (2 * π * I * ((⟨w, hw⟩ : ℍ) : ℂ)) := by
      change cexp (2 * π * I * (w + 1)) = cexp (2 * π * I * w)
      rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h]
  · have hw1 : (w + 1).im ≤ 0 := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw1,
      ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

theorem E2_cuspFunction_differentiable (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (cuspFunction 1 EisensteinSeries.E2) q :=
  differentiableAt_cuspFunction one_pos E2_periodic_x E2_mdifferentiable
    EisensteinSeries.isBoundedAtImInfty_E2 hq

theorem E2_cuspValue_eq_one : cuspFunction 1 EisensteinSeries.E2 0 = 1 := by
  have hs : ∀ τ : ℍ, HasSum (fun m : ℕ => (if m = 0 then (1 : ℂ) else
      -24 * (ArithmeticFunction.sigma 1 m : ℂ)) • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (EisensteinSeries.E2 τ) := fun τ => by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 τ
  have h := (hasFPowerSeriesOnBall_cuspFunction one_pos (cuspFunction_analytic_at_zero E2_cuspFunction_differentiable) hs).coeff_zero
    (fun _ => 0)
  rw [← h]
  simp

theorem modularForm_periodic {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) ((1 : ℝ) : ℂ) :=
  SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL

theorem modularForm_cuspFunction_differentiable {k : ℤ} (f : ModularForm 𝒮ℒ k) (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (cuspFunction 1 f) q :=
  ModularFormClass.differentiableAt_cuspFunction f one_pos one_mem_strictPeriods_SL hq

theorem E_cuspValue_eq_one {k : ℕ} (hk : 3 ≤ k) (transfer_prop_a : Even k) : cuspFunction 1 (E hk) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos (cuspFunction_analytic_at_zero (modularForm_cuspFunction_differentiable _)) (modularForm_periodic _),
    ← UpperHalfPlane.qExpansion_coeff_zero one_pos (cuspFunction_analytic_at_zero (modularForm_cuspFunction_differentiable _)) (modularForm_periodic _)]
  exact EisensteinSeries.E_qExpansion_coeff_zero hk transfer_prop_a

theorem vanishing_modularForm_below_weight_12 {k : ℤ} (hk : k < 12) (g : ℍ → ℂ)
    (hinv : ∀ γ : SL(2, ℤ), g ∣[k] γ = g) (hg : MDiff g) (hlim : Tendsto g atImInfty (𝓝 0)) :
    g = 0 := by
  let f : ModularForm 𝒮ℒ k :=
    { toFun := g
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hinv γ
      holo' := hg
      bdd_at_cusps' := fun {c} hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hinv γ]
        exact hlim.isBigO_one ℝ }
  have hper := modularForm_periodic f
  have han := cuspFunction_analytic_at_zero (modularForm_cuspFunction_differentiable f)
  have h0 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos han hper]
    exact IsZeroAtImInfty.valueAtInfty_eq_zero hlim
  have hc : ModularForm.toCuspForm f h0 = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) _
  funext z
  have h1 := congrArg (fun F : CuspForm 𝒮ℒ k => F z) hc
  have h2 : f z = 0 := by simpa using h1
  exact h2

theorem I_cubed_eq_neg_I : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring


theorem D2_hasDerivAt (γ : SL(2, ℤ)) (z : ℍ) :
    HasDerivAt (EisensteinSeries.D2 γ ∘ ofComplex)
      (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹))) z := by
  have h := hasDerivAt_denom_zpow (γ : GL (Fin 2) ℝ) (-1) z
  simp at h
  have h' := h.const_mul (2 * π * I * (γ 1 0 : ℂ))
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp only [Function.comp_apply, EisensteinSeries.D2, ofComplex_apply_of_im_pos hw]
  rw [div_eq_mul_inv]

theorem modularForm_slAction_invariant {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) : (⇑f : ℍ → ℂ) ∣[k] γ = ⇑f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ ⟨γ, rfl⟩

theorem modular_form_sl2_action {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ) :
    f (γ • z) * denom γ z ^ (-k) = f z := by
  have h := congrFun (modularForm_slAction_invariant f γ) z
  rwa [SL_slash_apply] at h

def norm_one_eq_sum_normSq : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ - (EisensteinSeries.E2 τ ^ 2 - E₄ τ) / 12

def e4_over_eta4_sq : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex (⇑E₄) τ - 4 * 12⁻¹ * EisensteinSeries.E2 τ * E₄ τ + E₆ τ / 3

def eta2_over_eta3_cubed : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex (⇑E₆) τ - 6 * 12⁻¹ * EisensteinSeries.E2 τ * E₆ τ + E₄ τ ^ 2 / 2

theorem algebraic_identity_for_weight_transform {d c e2 weight_transform_param bounded_rational_projection_from_linear_map A B small_height_null_vector : ℂ} (hd : d ≠ 0)
    (h1 : B * (d ^ 2)⁻¹ = e2 - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I * c / d))
    (h2 : weight_transform_param - 1 / (2 * (π ^ 2 / 6)) * ((2 * π * I)⁻¹ * (2 * π * I * c * -(c * (d ^ 2)⁻¹))) =
      A * (d ^ 4)⁻¹ - 2 * (2 * π * I)⁻¹ * (c / d) * (e2 - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I * c / d)))
    (h3 : small_height_null_vector * (d ^ 4)⁻¹ = bounded_rational_projection_from_linear_map) :
    (A - (B ^ 2 - small_height_null_vector) / 12) * (d ^ 4)⁻¹ = weight_transform_param - (e2 ^ 2 - bounded_rational_projection_from_linear_map) / 12 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (A - (B ^ 2 - small_height_null_vector) / 12) * (d ^ 4)⁻¹ = A * (d ^ 4)⁻¹ - (B * (d ^ 2)⁻¹) ^ 2 / 12
    + small_height_null_vector * (d ^ 4)⁻¹ / 12 by ring, h1, sub_eq_iff_eq_add.mp h2.symm, h3]
  field_simp
  ring_nf
  simp only [I_sq, I_cubed_eq_neg_I]
  ring

theorem e2_derivative_correction_weight4_invariance (γ : SL(2, ℤ)) : norm_one_eq_sum_normSq ∣[(4 : ℤ)] γ = norm_one_eq_sum_normSq := by
  funext z
  rw [SL_slash_apply]
  have moller_character_formula : denom γ z ≠ 0 := denom_ne_zero _ _
  have h1 := congrFun (EisensteinSeries.E2_slash_action γ) z
  rw [SL_slash_apply] at h1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at h1
  have h2 := congrFun (Derivative.normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable
    (γ := γ)) z
  have hL : Derivative.normalizedDerivOfComplex (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) z =
      Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z - (1 / (2 * riemannZeta 2)) *
        ((2 * π * I)⁻¹ * (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹)))) := by
    rw [EisensteinSeries.E2_slash_action γ]
    have hE := (mdifferentiableAt_iff.mp (E2_mdifferentiable z)).hasDerivAt
    have hh := hE.sub ((D2_hasDerivAt γ z).const_mul (1 / (2 * riemannZeta 2)))
    have hd : deriv ((EisensteinSeries.E2 - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 γ) ∘
        ofComplex) (z : ℂ) = deriv (EisensteinSeries.E2 ∘ ofComplex) (z : ℂ) - 1 / (2 * riemannZeta 2) *
        (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹))) := hh.deriv
    simp only [Derivative.normalizedDerivOfComplex]
    rw [hd]
    ring
  rw [hL, EisensteinSeries.E2_slash_action γ, Pi.sub_apply, SL_slash_apply] at h2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at h2
  have h3 := modular_form_sl2_action E₄ γ z
  rw [riemannZeta_two] at h1 h2
  have e2 : denom γ z ^ (-2 : ℤ) = ((denom γ z) ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have bounded_rational_projection_from_linear_map : denom γ z ^ (-4 : ℤ) = ((denom γ z) ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have block_two_two_one : denom γ z ^ (-(2 + 2) : ℤ) = ((denom γ z) ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [e2] at h1
  rw [block_two_two_one] at h2
  rw [bounded_rational_projection_from_linear_map] at h3 ⊢
  push_cast at h2
  unfold norm_one_eq_sum_normSq
  exact algebraic_identity_for_weight_transform (c := ((γ 1 0 : ℤ) : ℂ)) moller_character_formula (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)

theorem e4_derivative_correction_weight6_invariance (γ : SL(2, ℤ)) : e4_over_eta4_sq ∣[(6 : ℤ)] γ = e4_over_eta4_sq := by
  funext z
  rw [SL_slash_apply]
  have hs := congrFun (Derivative.serreDerivative_slash_invariant (k := ((4 : ℕ) : ℤ))
    (ModularFormClass.holo E₄) (γ := γ) (modularForm_slAction_invariant E₄ γ)) z
  rw [SL_slash_apply, Derivative.serreDerivative_apply, Derivative.serreDerivative_apply] at hs
  have reduction_coordinate_height_dichotomy := modular_form_sl2_action E₆ γ z
  unfold e4_over_eta4_sq
  push_cast at hs reduction_coordinate_height_dichotomy ⊢
  norm_num at hs reduction_coordinate_height_dichotomy ⊢
  linear_combination hs + reduction_coordinate_height_dichotomy / 3

theorem e2_derivative_correction_meromorphic : MDiff norm_one_eq_sum_normSq := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp (Derivative.normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable)
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  exact a.sub (((b.pow 2).sub c).div_const 12)

theorem e2_tends_to_one : Tendsto EisensteinSeries.E2 atImInfty (𝓝 1) := by
  have h := f_tendsto_cuspValue E2_periodic_x E2_cuspFunction_differentiable
  rwa [E2_cuspValue_eq_one] at h

theorem even_eisenstein_tends_to_one {k : ℕ} (hk : 3 ≤ k) (transfer_prop_a : Even k) : Tendsto (⇑(E hk)) atImInfty (𝓝 1) := by
  have h := f_tendsto_cuspValue (modularForm_periodic (E hk)) (modularForm_cuspFunction_differentiable (E hk))
  rwa [E_cuspValue_eq_one hk transfer_prop_a] at h

theorem e2_derivative_correction_tends_to_zero : Tendsto norm_one_eq_sum_normSq atImInfty (𝓝 0) := by
  have h := (normalizedDeriv_tendsto_zero E2_periodic_x E2_cuspFunction_differentiable).sub
    (((e2_tends_to_one.pow 2).sub (even_eisenstein_tends_to_one (k := 4) (by norm_num) ⟨2, rfl⟩)).div_const 12)
  rw [show (0 : ℂ) = 0 - (1 ^ 2 - 1) / 12 by norm_num]
  exact h

theorem e6_derivative_correction_weight8_invariance (γ : SL(2, ℤ)) : eta2_over_eta3_cubed ∣[(8 : ℤ)] γ = eta2_over_eta3_cubed := by
  funext z
  rw [SL_slash_apply]
  have hs := congrFun (Derivative.serreDerivative_slash_invariant (k := ((6 : ℕ) : ℤ))
    (ModularFormClass.holo E₆) (γ := γ) (modularForm_slAction_invariant E₆ γ)) z
  rw [SL_slash_apply, Derivative.serreDerivative_apply, Derivative.serreDerivative_apply] at hs
  have h4 := modular_form_sl2_action E₄ γ z
  unfold eta2_over_eta3_cubed
  push_cast at hs h4 ⊢
  norm_num at hs h4 ⊢
  have sq_eq := congrArg (fun x : ℂ => x ^ 2) h4
  linear_combination hs + sq_eq / 2

theorem e4_derivative_correction_meromorphic : MDiff e4_over_eta4_sq := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp
    (Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo E₄))
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have e := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  exact (a.sub ((b.const_mul (4 * 12⁻¹)).mul c)).add (e.div_const 3)

theorem e6_derivative_correction_meromorphic : MDiff eta2_over_eta3_cubed := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp
    (Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo E₆))
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have e := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  exact (a.sub ((b.const_mul (6 * 12⁻¹)).mul e)).add ((c.pow 2).div_const 2)

theorem e4_tends_to_one : Tendsto (⇑E₄) atImInfty (𝓝 1) := even_eisenstein_tends_to_one _ ⟨2, rfl⟩

theorem e6_tends_to_one : Tendsto (⇑E₆) atImInfty (𝓝 1) := even_eisenstein_tends_to_one _ ⟨3, rfl⟩

theorem tendsto_at_im_infinity_eisenstein_derivatives_2 : Tendsto e4_over_eta4_sq atImInfty (𝓝 0) := by
  have h := ((normalizedDeriv_tendsto_zero (modularForm_periodic E₄) (modularForm_cuspFunction_differentiable E₄)).sub
    ((e2_tends_to_one.const_mul (4 * 12⁻¹)).mul e4_tends_to_one)).add (e6_tends_to_one.div_const 3)
  rw [show (0 : ℂ) = 0 - 4 * 12⁻¹ * 1 * 1 + 1 / 3 by norm_num]
  exact h

theorem tendsto_at_im_infinity_eisenstein_derivatives_3 : Tendsto eta2_over_eta3_cubed atImInfty (𝓝 0) := by
  have h := ((normalizedDeriv_tendsto_zero (modularForm_periodic E₆) (modularForm_cuspFunction_differentiable E₆)).sub
    ((e2_tends_to_one.const_mul (6 * 12⁻¹)).mul e6_tends_to_one)).add ((e4_tends_to_one.pow 2).div_const 2)
  rw [show (0 : ℂ) = 0 - 6 * 12⁻¹ * 1 * 1 + 1 ^ 2 / 2 by norm_num]
  exact h

theorem quadratic_form_norm_one_is_zero : norm_one_eq_sum_normSq = 0 := vanishing_modularForm_below_weight_12 (k := 4) (by norm_num) norm_one_eq_sum_normSq e2_derivative_correction_weight4_invariance e2_derivative_correction_meromorphic e2_derivative_correction_tends_to_zero

theorem eq_zero_eisenstein_derivatives_2 : e4_over_eta4_sq = 0 := vanishing_modularForm_below_weight_12 (k := 6) (by norm_num) e4_over_eta4_sq e4_derivative_correction_weight6_invariance e4_derivative_correction_meromorphic tendsto_at_im_infinity_eisenstein_derivatives_2

theorem eq_zero_eisenstein_derivatives_3 : eta2_over_eta3_cubed = 0 := vanishing_modularForm_below_weight_12 (k := 8) (by norm_num) eta2_over_eta3_cubed e6_derivative_correction_weight8_invariance e6_derivative_correction_meromorphic tendsto_at_im_infinity_eisenstein_derivatives_3

theorem eisenstein_derivative_identities_hold : slice_height_bound := by
  intro τ
  have a := congrFun quadratic_form_norm_one_is_zero τ
  have b := congrFun eq_zero_eisenstein_derivatives_2 τ
  have c := congrFun eq_zero_eisenstein_derivatives_3 τ
  simp only [norm_one_eq_sum_normSq, e4_over_eta4_sq, eta2_over_eta3_cubed, Pi.zero_apply] at a b c
  exact ⟨by linear_combination a, by linear_combination b, by linear_combination c⟩

theorem mem_analytic_family_iff (f : unit_interval → ℂ) :
    f ∈ height_growth_analytic ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : unit_interval, f t = F t := Iff.rfl

theorem compose_mdiff_preserves_family {φ : ℍ → ℂ} (hφ : MDiff φ) {z : unit_interval → ℂ} (h_z_in_analytic : z ∈ height_growth_analytic)
    (hz : ∀ s, 0 < (z s).im) : (fun s => φ ⟨z s, hz s⟩) ∈ height_growth_analytic := by
  rw [mem_analytic_family_iff] at h_z_in_analytic ⊢
  obtain ⟨F, hF, h_factorization_3⟩ := h_z_in_analytic
  refine ⟨fun u => (φ ∘ ofComplex) (F u), ?_, ?_⟩
  · intro u hu
    have h_im_pos_2 : 0 < (F u).im := by rw [← show z ⟨u, hu⟩ = F u from h_factorization_3 ⟨u, hu⟩]; exact hz _
    have hA : AnalyticAt ℂ (φ ∘ ofComplex) (F u) :=
      (UpperHalfPlane.mdifferentiable_iff.mp hφ).analyticOnNhd isOpen_upperHalfPlaneSet (F u) h_im_pos_2
    exact (hA.restrictScalars (𝕜 := ℝ)).comp (hF u hu)
  · intro t
    simp only [Function.comp_apply]
    rw [← h_factorization_3 t, ofComplex_apply_of_im_pos (hz t)]

theorem eq_deriv_of_extension {f : unit_interval → ℂ} {H : ℝ → ℂ} (hH : ∀ t : unit_interval, f t = H t) (s : unit_interval) :
    pullback_section f s = deriv H s := by
  unfold pullback_section
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds s.2] with t ht
  rw [extend_by_zero_germ_foundation, dif_pos ht, hH]

theorem has_deriv_composed_mdiff_analytic {φ : ℍ → ℂ} (hφ : MDiff φ) {F : ℝ → ℂ} {u : ℝ}
    (hF : AnalyticAt ℝ F u) (h_im_pos_2 : 0 < (F u).im) :
    HasDerivAt (fun v => (φ ∘ ofComplex) (F v))
      (2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨F u, h_im_pos_2⟩ * deriv F u) u := by
  have h1 : DifferentiableAt ℂ (φ ∘ ofComplex) (F u) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (hφ ⟨F u, h_im_pos_2⟩)
  have h2 := h1.hasDerivAt.comp u hF.differentiableAt.hasDerivAt
  have h3 : deriv (φ ∘ ofComplex) (F u) =
      2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨F u, h_im_pos_2⟩ := by
    simp only [Derivative.normalizedDerivOfComplex]
    rw [← mul_assoc, mul_inv_cancel₀ two_pi_I_ne_zero_2, one_mul]
  rw [← h3]
  exact h2

theorem composed_mdiff_formula {φ : ℍ → ℂ} (hφ : MDiff φ) {z : unit_interval → ℂ} {F : ℝ → ℂ}
    (hF : AnalyticOnNhd ℝ F (Set.Ioo 0 1)) (h_factorization_3 : ∀ t : unit_interval, z t = F t) (hz : ∀ s, 0 < (z s).im)
    (s : unit_interval) :
    pullback_section (fun s => φ ⟨z s, hz s⟩) s =
      2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨z s, hz s⟩ * deriv F s := by
  have hH : ∀ t : unit_interval, φ ⟨z t, hz t⟩ = (φ ∘ ofComplex) (F t) := fun t => by
    simp only [Function.comp_apply]
    rw [← h_factorization_3 t, ofComplex_apply_of_im_pos (hz t)]
  have hFs : 0 < (F s).im := by rw [← h_factorization_3 s]; exact hz s
  rw [eq_deriv_of_extension (f := fun s => φ ⟨z s, hz s⟩) (H := fun v => (φ ∘ ofComplex) (F v)) hH s,
    (has_deriv_composed_mdiff_analytic hφ (hF s s.2) hFs).deriv]
  have he : (⟨F s, hFs⟩ : ℍ) = ⟨z s, hz s⟩ := UpperHalfPlane.ext (h_factorization_3 s).symm
  rw [he]

theorem e4_cubed_ne_e6_squared (τ : ℍ) : E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0 := fun h =>
  discriminant_ne_zero τ (by rw [discriminant_eq_E₄_cube_sub_E₆_sq, h, zero_div])

theorem j_invariant_formula_eisenstein_derivatives (τ : ℍ) : abc_analytic_foundation.j_invariant_abc_analytic_foundation τ = 1728 * E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2) := by
  simp only [abc_analytic_foundation.j_invariant_abc_analytic_foundation]
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, div_div_eq_mul_div]
  ring

theorem j_invariant_differentiable_on_upper_half_plane : DifferentiableOn ℂ ideal_geometry_conjectures.upper_half_part {w : ℂ | 0 < w.im} := by
  have a := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have b := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  refine (((a.pow 3).const_mul 1728).div ((a.pow 3).sub (b.pow 2)) ?_).congr ?_
  · intro w _
    exact e4_cubed_ne_e6_squared (ofComplex w)
  · intro w hw
    change ideal_geometry_conjectures.upper_half_part w = 1728 * E₄ (ofComplex w) ^ 3 / (E₄ (ofComplex w) ^ 3 - E₆ (ofComplex w) ^ 2)
    rw [ideal_geometry_conjectures.upper_half_part, dif_pos (show 0 < w.im from hw), j_invariant_formula_eisenstein_derivatives, ofComplex_apply_of_im_pos hw]

theorem j_invariant_nonconstant (c : ℂ) : ∃ τ : ℍ, abc_analytic_foundation.j_invariant_abc_analytic_foundation τ ≠ c := by
  by_contra h
  push Not at h
  have h1 : Tendsto (fun τ : ℍ => E₄ τ ^ 3) atImInfty (𝓝 1) := by simpa using e4_tends_to_one.pow 3
  have h2 : Tendsto (fun τ : ℍ => E₄ τ ^ 3) atImInfty (𝓝 (c * (1 ^ 3 - 1 ^ 2) / 1728)) := by
    refine ((((e4_tends_to_one.pow 3).sub (e6_tends_to_one.pow 2)).const_mul c).div_const 1728).congr
      (fun τ => ?_)
    have h3 := h τ
    rw [j_invariant_formula_eisenstein_derivatives] at h3
    rw [← h3]
    field_simp [e4_cubed_ne_e6_squared τ]
  have h4 := tendsto_nhds_unique h1 h2
  norm_num at h4

theorem j_invariant_locally_nonconstant (kronecker_delta_index : ℂ) (hw0 : 0 < kronecker_delta_index.im) (c : ℂ) : ∀ᶠ w in 𝓝[≠] kronecker_delta_index, ideal_geometry_conjectures.upper_half_part w ≠ c := by
  by_contra h
  rw [Filter.not_eventually] at h
  simp only [ne_eq, not_not] at h
  have q_exists := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (j_invariant_differentiable_on_upper_half_plane.analyticOnNhd isOpen_upperHalfPlaneSet) analyticOnNhd_const
    (convex_halfSpace_im_gt 0).isPreconnected hw0 h
  obtain ⟨τ, hτ⟩ := j_invariant_nonconstant c
  apply hτ
  have h5 := q_exists (show 0 < (τ : ℂ).im from τ.im_pos)
  simp only [ideal_geometry_conjectures.upper_half_part, dif_pos (show 0 < (τ : ℂ).im from τ.im_pos)] at h5
  exact h5

theorem injective_map_preserves_distinctness (z : unit_interval → ℂ) (h_z_in_analytic : z ∈ height_growth_analytic) (hz : ∀ s, 0 < (z s).im) :
    (∃ s s' : unit_interval, z s ≠ z s') → ∃ s s' : unit_interval, ideal_geometry_conjectures.upper_half_part (z s) ≠ ideal_geometry_conjectures.upper_half_part (z s') := by
  rw [mem_analytic_family_iff] at h_z_in_analytic
  obtain ⟨F, hF, h_factorization_3⟩ := h_z_in_analytic
  rintro ⟨s1, s2, kernel_nonzero⟩
  by_contra hcon
  push Not at hcon
  apply kernel_nonzero
  have h_im_pos_2 : 0 < (F s1).im := by rw [← h_factorization_3 s1]; exact hz s1
  have delta_neighborhood : ∃ᶠ u in 𝓝[≠] (s1 : ℝ), F u = F s1 := by
    by_contra submodule_bounded_integer_generator
    rw [Filter.not_frequently] at submodule_bounded_integer_generator
    have left_kernel_of_one_minus_eps := j_invariant_locally_nonconstant (F s1) h_im_pos_2 (ideal_geometry_conjectures.upper_half_part (z s1))
    have hT : Tendsto F (𝓝[≠] (s1 : ℝ)) (𝓝[≠] (F s1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hF s1 s1.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) submodule_bounded_integer_generator
    have h1 := hT.eventually left_kernel_of_one_minus_eps
    have h2 : ∀ᶠ u in 𝓝[≠] (s1 : ℝ), u ∈ Set.Ioo (0 : ℝ) 1 :=
      eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds s1.2)
    obtain ⟨u, hu1, hu2⟩ := (h1.and h2).exists
    have h3 := hcon ⟨u, hu2⟩ s1
    rw [h_factorization_3 ⟨u, hu2⟩] at h3
    exact hu1 h3
  have hconst := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hF analyticOnNhd_const
    isPreconnected_Ioo s1.2 delta_neighborhood
  rw [h_factorization_3 s1, h_factorization_3 s2]
  exact (hconst s2.2).symm

end

end ideal_geometry_conjectures.Z.eisenstein_derivatives

namespace ideal_geometry_conjectures.Z

open UpperHalfPlane hiding I
open Real Complex ModularForm eisenstein_derivatives

theorem eisenstein_identities_for_Z : ideal_geometry_conjectures.Z.slice_height_bound := eisenstein_derivative_identities_hold

theorem j_invariant_differential_relation_for_Z : ideal_geometry_conjectures.Z.asymptotic_height_bound := by
  intro z h_z_in_analytic hz
  have hypothesis_copy := h_z_in_analytic
  rw [mem_analytic_family_iff] at hypothesis_copy
  obtain ⟨F, hF, h_factorization_3⟩ := hypothesis_copy
  refine ⟨?_, compose_mdiff_preserves_family E2_mdifferentiable h_z_in_analytic hz, compose_mdiff_preserves_family (ModularFormClass.holo E₄) h_z_in_analytic hz,
    compose_mdiff_preserves_family (ModularFormClass.holo E₆) h_z_in_analytic hz, ?_, injective_map_preserves_distinctness z h_z_in_analytic hz⟩
  · rw [mem_analytic_family_iff]
    refine ⟨fun u => 2 * π * I / 12 * F u, fun u hu => analyticAt_const.mul (hF u hu), fun t => ?_⟩
    simp only [h_factorization_3 t]
    ring
  · intro s
    dsimp only
    have hP := composed_mdiff_formula E2_mdifferentiable hF h_factorization_3 hz s
    have hQ := composed_mdiff_formula (ModularFormClass.holo E₄) hF h_factorization_3 hz s
    have hR := composed_mdiff_formula (ModularFormClass.holo E₆) hF h_factorization_3 hz s
    have ht : pullback_section (fun s => 2 * π * I * z s / 12) s = 2 * π * I / 12 * deriv F s := by
      rw [eq_deriv_of_extension (f := fun s => 2 * π * I * z s / 12) (H := fun u => 2 * π * I / 12 * F u) (fun t => by simp only [h_factorization_3 t]; ring) s]
      exact ((hF s s.2).differentiableAt.hasDerivAt.const_mul _).deriv
    obtain ⟨r1, r2, real_inequality_convexity⟩ := eisenstein_identities_for_Z ⟨z s, hz s⟩
    rw [hP, hQ, hR, ht, r1, r2, real_inequality_convexity]
    refine ⟨by ring, by ring, by ring, fun h => e4_cubed_ne_e6_squared ⟨z s, hz s⟩ (sub_eq_zero.mpr h), ?_⟩
    simp only [ideal_geometry_conjectures.append_five, ideal_geometry_conjectures.upper_half_part, dif_pos (hz s), j_invariant_formula_eisenstein_derivatives]

end ideal_geometry_conjectures.Z
