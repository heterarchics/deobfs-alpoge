module

public import Proofs.positive_type_character
public import Proofs.character_spectrum_bounds
public import Proofs.prime_ideal_norm_map
public import Proofs.galois_l_function_identity_2
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace spectral_character_approximation.l_function_analytic

open NumberField

private theorem galois_subgroup_correspondence {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    (H : Subgroup Gal(M/ℚ)) : ∃ F : IntermediateField ℚ M, decomposition_subgroup F M = H := by
  refine ⟨IntermediateField.fixedField H, ?_⟩
  conv_rhs => rw [← IntermediateField.fixingSubgroup_fixedField H]
  ext σ
  change (∀ x : IntermediateField.fixedField H,
      σ (algebraMap (IntermediateField.fixedField H) M x) =
        algebraMap (IntermediateField.fixedField H) M x) ↔
    σ ∈ _root_.fixingSubgroup Gal(M/ℚ) ((IntermediateField.fixedField H : IntermediateField ℚ M) : Set M)
  rw [mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    exact h ⟨y, hy⟩
  · intro h x
    exact h x x.2

private theorem completed_function_vanishes_at_one {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K) {ξ f : ℂ → ℂ}
    (h_diff_at : Differentiable ℂ ξ)
    (h_deriv_at_slope : ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.GammaFactors s * c.LSeries_2 s)
    (h_val_bound_5 : ξ 1 = 0) (hfd : Differentiable ℂ f)
    (hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.LSeries_2 s) :
    f 1 = 0 := by
  have h_inv_decomposition : Differentiable ℂ fun s => (c.GammaFactors s)⁻¹ := by
    have h : (fun s => (c.GammaFactors s)⁻¹) = fun s =>
        ((Complex.Gammaℝ s)⁻¹) ^ (NumberField.InfinitePlace.nrRealPlaces K - c.real_infinite_places.card) *
          ((Complex.Gammaℝ (s + 1))⁻¹) ^ c.real_infinite_places.card *
          ((Complex.Gammaℂ s)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces K := by
      funext s
      simp only [HeckeCharacter.GammaFactors, mul_inv, inv_pow]
    rw [h]
    have h1 : Differentiable ℂ fun s : ℂ => (Complex.Gammaℝ (s + 1))⁻¹ :=
      Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
    exact ((Complex.differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul
      (Complex.differentiable_Gammaℂ_inv.pow _)
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set g : ℂ → ℂ := fun s => ξ s * (s⁻¹ * (c.GammaFactors s)⁻¹) with hg
  have hgd : DifferentiableOn ℂ g U := by
    intro z hz
    have norm_nonneg_z : z ≠ 0 := by
      rintro rfl
      simp [hU] at hz
    exact ((h_diff_at z).mul ((differentiableAt_id.inv norm_nonneg_z).mul (h_inv_decomposition z))).differentiableWithinAt
  have hV : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hfg : Set.EqOn f g U := by
    refine (hfd.differentiableOn.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      (hgd.analyticOnNhd hUo) (convex_halfSpace_re_gt 0).isPreconnected
      (show (2 : ℂ) ∈ U by simp [hU]) ?_
    filter_upwards [hV] with s hs
    have hs' : 1 < s.re := hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs'
    have hΓ : c.GammaFactors s ≠ 0 := by
      simp only [HeckeCharacter.GammaFactors]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)) (pow_ne_zero _ ?_)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
      · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
        exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
          (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
    rw [hfeq s hs']
    show (s - 1) * c.LSeries_2 s = ξ s * (s⁻¹ * (c.GammaFactors s)⁻¹)
    rw [h_deriv_at_slope s hs', show s * (s - 1) * c.GammaFactors s * c.LSeries_2 s * (s⁻¹ * (c.GammaFactors s)⁻¹)
      = (s * s⁻¹) * (c.GammaFactors s * (c.GammaFactors s)⁻¹) * ((s - 1) * c.LSeries_2 s) by ring,
      mul_inv_cancel₀ hs0, mul_inv_cancel₀ hΓ, one_mul, one_mul]
  rw [hfg (show (1 : ℂ) ∈ U by simp [hU])]
  simp only [hg, h_val_bound_5, zero_mul]

private theorem extend_function_with_polynomial_growth {f L : ℂ → ℂ} (hfd : Differentiable ℂ f) (hf1 : f 1 = 0)
    (hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * L s) {C B : ℝ}
    (hfb : ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, 1 < s.re → F s = L s) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖F s‖ ≤ C * (1 + ‖s‖) ^ B := by
  have h_exists_f_2 : Differentiable ℂ (dslope f 1) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hfd.differentiableOn)
  have complex_sign_to_zmod2 : ∀ s : ℂ, s ≠ 1 → dslope f 1 s = f s / (s - 1) := by
    intro s hs
    rw [dslope_of_ne f hs, slope_def_field, hf1, sub_zero]
  obtain ⟨M0, omega1_relation⟩ :=
    (isCompact_closedBall (1 : ℂ) 1).exists_bound_of_continuousOn h_exists_f_2.continuous.continuousOn
  refine ⟨dslope f 1, h_exists_f_2, fun s hs => ?_, max C 0 + max M0 0, max B 0, fun s hs => ?_⟩
  · have hs1 : s ≠ 1 := by
      rintro rfl
      simp at hs
    rw [complex_sign_to_zmod2 s hs1, hfeq s hs]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)
  · have hx1 : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
    have hX : (1 : ℝ) ≤ (1 + ‖s‖) ^ max B 0 := Real.one_le_rpow hx1 (le_max_right B 0)
    have hXB : (1 + ‖s‖) ^ B ≤ (1 + ‖s‖) ^ max B 0 :=
      Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left B 0)
    have hpos : 0 ≤ (1 + ‖s‖) ^ B := Real.rpow_nonneg (by linarith) B
    have valuation_compat_3 := le_max_right C 0
    have hM := le_max_right M0 0
    by_cases hd : ‖s - 1‖ ≤ 1
    · have hb := omega1_relation s (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hd)
      nlinarith [le_max_left M0 0, mul_nonneg hM (sub_nonneg.mpr hX),
        mul_nonneg valuation_compat_3 (by linarith : (0 : ℝ) ≤ (1 + ‖s‖) ^ max B 0)]
    · push_neg at hd
      have hs1 : s ≠ 1 := by
        rintro rfl
        norm_num at hd
      have hb : ‖dslope f 1 s‖ ≤ ‖f s‖ := by
        rw [complex_sign_to_zmod2 s hs1, norm_div]
        exact div_le_self (norm_nonneg _) hd.le
      have hf := hfb s hs
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left C 0) hpos,
        mul_le_mul_of_nonneg_left hXB valuation_compat_3,
        mul_nonneg hM (by linarith : (0 : ℝ) ≤ (1 + ‖s‖) ^ max B 0)]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem arthin_l_function_entire_extension (hH : Hecke_functional_equation_and_growth) (hR : Artin_from_Hecke) (H : Subgroup Gal(M/ℚ))
    (ψ : H →* ℂˣ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_triviality_indicator ψ * Complex.exp (L_function_series (induced_character H ψ) s)) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖F s‖ ≤ C * (1 + ‖s‖) ^ B := by
  classical
  obtain ⟨ackermann_13, rfl⟩ := galois_subgroup_correspondence H
  let e : Gal(M/ackermann_13) →* decomposition_subgroup ackermann_13 M :=
    { toFun := fun σ => ⟨σ.restrictScalars ℚ, fun x => σ.commutes x⟩
      map_one' := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      map_mul' := fun _ _ => Subtype.ext (AlgEquiv.ext fun _ => rfl) }
  set ψ' : Gal(M/ackermann_13) →* ℂˣ := ψ.comp e
  have he : ∀ h : decomposition_subgroup ackermann_13 M, e (elem_of_decomposition_subgroup h) = h :=
    fun h => Subtype.ext (AlgEquiv.ext fun _ => rfl)
  have hind : induced_character (decomposition_subgroup ackermann_13 M) ψ = induced_function (decomposition_subgroup ackermann_13 M) (phi_eval_on_decomposition fun g => (ψ' g : ℂ)) := by
    funext g
    unfold induced_character
    congr 1
  obtain ⟨c, hc, -⟩ := hR ackermann_13 M ψ'
  have hrc : is_arith_frob_condition ψ' c := hc
  have hL : ∀ s : ℂ, 1 < s.re →
      Complex.exp (L_function_series (induced_character (decomposition_subgroup ackermann_13 M) ψ) s) = c.LSeries_2 s := by
    intro s hs
    rw [hind, galois_l_function.artin_l_function_galois_invariance (fun g => (ψ' g : ℂ)) hs]
    exact galois_l_function.galois_l_function_identity ψ' c hrc hs
  obtain ⟨⟨ξ, h_diff_at, h_deriv_at_slope, xi_ne_zero⟩, f, hfd, hfeq, C, B, hfb⟩ := hH ackermann_13 c
  by_cases hψ : ψ = 1
  · refine ⟨f, hfd, fun s hs => ?_, C, B, hfb⟩
    rw [hfeq s hs, hL s hs, character_triviality_indicator, if_pos hψ, pow_one]
  · have hnp : ¬ c.is_trivial := by
      intro hP
      apply hψ
      have h1 := hecke_character_trivial_under_conditions ψ' c hrc hP
      refine MonoidHom.ext fun h => ?_
      have h2 : ψ' (elem_of_decomposition_subgroup h) = 1 := by rw [h1]; rfl
      rw [MonoidHom.one_apply, ← he h]
      exact h2
    have hf1 := completed_function_vanishes_at_one c h_diff_at h_deriv_at_slope (xi_ne_zero hnp).1 hfd hfeq
    obtain ⟨F, h_exists_f_2, h_f_eq_enreal, C', B', h_norm_bound_9⟩ := extend_function_with_polynomial_growth hfd hf1 hfeq hfb
    refine ⟨F, h_exists_f_2, fun s hs => ?_, C', B', h_norm_bound_9⟩
    rw [h_f_eq_enreal s hs, hL s hs, character_triviality_indicator, if_neg hψ, pow_zero, one_mul]

end spectral_character_approximation.l_function_analytic
