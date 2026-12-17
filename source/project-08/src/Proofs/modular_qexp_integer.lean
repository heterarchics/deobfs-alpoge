module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace valuation_height_bounds_4.modular_form_qexp

open diophantine_approximation_height_bounds UpperHalfPlane Matrix CongruenceSubgroup Filter
open scoped MatrixGroups ModularForm Classical Topology Manifold

private lemma operator_identity {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) : weil_tensor_action ρ 1 φ x = φ x := by
  simp only [weil_tensor_action, map_one]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hy (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply_ne hi])]
    simp
  · simp

private lemma norm_lt_one_in_open_ball {q : ℂ} (hq : ‖q‖ < 1) : q ∈ Metric.eball (0 : ℂ) 1 := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact ENNReal.ofReal_lt_one.mpr hq

private lemma qparam_series_is_mdifferentiable {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Function.Periodic.qParam h τ ^ m) (f τ)) : MDiff f := by
  set P := FormalMultilinearSeries.ofScalars ℂ c
  have delta_bound_hypothesis : 1 ≤ P.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr hr1 => ?_
    have h_rprime_le_card : (r : ℝ) < 1 := by exact_mod_cast hr1
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    set t : ℝ := -h * Real.log r / (2 * Real.pi)
    have ht : 0 < t := by
      have := Real.log_neg hr0 h_rprime_le_card
      have : 0 < -h * Real.log r := by nlinarith
      positivity
    let τ : ℍ := ⟨Complex.I * t, by simpa using ht⟩
    have hq : ‖Function.Periodic.qParam h τ‖ = r := by
      rw [Function.Periodic.norm_qParam]
      have : (τ : ℂ).im = t := by simp [τ]
      rw [this]
      simp only [t]
      rw [show -2 * Real.pi * (-h * Real.log r / (2 * Real.pi)) / h = Real.log r by
        field_simp]
      exact Real.exp_log hr0
    refine P.le_radius_of_tendsto (l := 0) ?_
    have := (hf τ).summable.tendsto_atTop_zero.norm
    simp only [norm_mul, norm_pow, hq, norm_zero] at this
    simpa [P, FormalMultilinearSeries.ofScalars_norm] using this
  have hP : HasFPowerSeriesOnBall P.sum P 0 P.radius :=
    P.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one delta_bound_hypothesis)
  have complex_sign_to_zmod2 : ∀ z : ℂ, 0 < z.im → P.sum (Function.Periodic.qParam h z) =
      f (ofComplex z) := by
    intro z hz
    have hz' : (ofComplex z : ℂ) = z := by simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    have hmem : Function.Periodic.qParam h z ∈ Metric.eball (0 : ℂ) P.radius := by
      refine Metric.eball_subset_eball delta_bound_hypothesis ?_
      exact norm_lt_one_in_open_ball (Function.Periodic.norm_qParam_lt_one hh hz)
    have h1 := hP.hasSum hmem
    simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, P] at h1
    have h2 := hf (ofComplex z)
    rw [hz'] at h2
    exact h1.unique h2
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z => P.sum (Function.Periodic.qParam h z)) ?_ ?_
  · intro z hz
    have hmem : Function.Periodic.qParam h z ∈ Metric.eball (0 : ℂ) P.radius := by
      refine Metric.eball_subset_eball delta_bound_hypothesis ?_
      exact norm_lt_one_in_open_ball (Function.Periodic.norm_qParam_lt_one hh hz)
    exact ((hP.differentiableOn _ hmem).differentiableAt
      (Metric.isOpen_eball.mem_nhds hmem)).comp z
      (Function.Periodic.differentiable_qParam z) |>.differentiableWithinAt
  · intro z hz
    exact (complex_sign_to_zmod2 z hz).symm

theorem modular_form_integer_qexp_coefficients (hMod : theta_series_modular_transformation_valuation_height_bounds_5) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hp : 20 ≤ p)
    (hT : is_admissible_triple_valuation_height_bounds_5 p n s k) (hκ : is_valid_theta_kernel n κ) (hρ : is_valid_weil_representation ρ) (x : Fin 3 → ZMod p) :
    ∃ f : ModularForm (Gamma p) k, (⇑f = fun τ => eta_power_theta_series κ s τ x) ∧
      ∀ m, ∃ c : ℤ, (qExpansion p f).coeff m = c := by
  obtain ⟨h_discriminant_div, exp_nilpotent_intertiner⟩ := hMod p n s k κ ρ hp hT hκ hρ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsum : ∀ y : Fin 3 → ZMod p, ∃ a : ℕ → ℤ, ∀ τ : ℍ,
      HasSum (fun m => (a m : ℂ) * Function.Periodic.qParam p τ ^ m) (eta_power_theta_series κ s τ y) :=
    fun y => by
      obtain ⟨a, b, h, -⟩ := exp_nilpotent_intertiner y
      exact ⟨a, fun τ => (h τ).1⟩
  have hbdd : ∀ y : Fin 3 → ZMod p, IsBoundedAtImInfty (fun τ => eta_power_theta_series κ s τ y) := fun y => by
    obtain ⟨a, ha⟩ := hsum y
    exact isBoundedAtImInfty_of_hasSum_qExpansion hp0 (fun τ => by simpa [smul_eq_mul] using ha τ)
  obtain ⟨a, ha⟩ := hsum x
  let f : ModularForm (Gamma p) k :=
    { toFun := fun τ => eta_power_theta_series κ s τ x
      slash_action_eq' := by
        intro γ hγ
        obtain ⟨A, hA, rfl⟩ := hγ
        ext τ
        calc _ = ((fun τ => eta_power_theta_series κ s τ x) ∣[(k : ℤ)] A) τ := rfl
          _ = _ := by rw [h_discriminant_div A τ x, Gamma_mem'.mp hA, operator_identity]
      holo' := qparam_series_is_mdifferentiable hp0 ha
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        have h_sum_elim_eq : (fun τ => eta_power_theta_series κ s τ x) ∣[(k : ℤ)] γ = fun τ =>
            ∑ y, (∏ i, ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (y i)) *
              eta_power_theta_series κ s τ y := funext fun τ => h_discriminant_div γ τ x
        change IsBoundedAtImInfty ((fun τ => eta_power_theta_series κ s τ x) ∣[(k : ℤ)] γ)
        rw [h_sum_elim_eq]
        exact Asymptotics.IsBigO.fun_sum fun y _ => (hbdd y).const_mul_left _ }
  refine ⟨f, rfl, fun m => ⟨a m, ?_⟩⟩
  have hΓ : (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  exact (ModularFormClass.qExpansion_coeff_unique hp0 hΓ (f := f)
    (fun τ => by
      rw [show f τ = eta_power_theta_series κ s τ x from rfl]
      simpa [smul_eq_mul] using ha τ) m).symm

end valuation_height_bounds_4.modular_form_qexp
