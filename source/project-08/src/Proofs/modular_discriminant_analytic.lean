module
public import Proofs.analytic_torsion_convergence
public import Proofs.analytic_conjugation
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries Complex Filter Topology
open scoped MatrixGroups ModularForm

private noncomputable def discriminant_delta (z : ℂ) : ℂ :=
  ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 - ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2

private lemma modular_form_analytic {k : ℤ} (f : ModularForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) z :=
  DifferentiableOn.analyticAt (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma modular_form_transformation {k : ℕ} (f : ModularForm 𝒮ℒ k) {a b c d : ℤ}
    (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    f (UpperHalfPlane.ofComplex (moebius_transform a b c d z)) =
      (c * z + d) ^ k * f (UpperHalfPlane.ofComplex z) := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two_of, h]⟩
  let w : UpperHalfPlane := ⟨z, hz⟩
  have hγ : ((γ • w : UpperHalfPlane) : ℂ) = moebius_transform a b c d z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ, w, moebius_transform]
  have h1 : UpperHalfPlane.ofComplex (moebius_transform a b c d z) = γ • w := by
    rw [← hγ]; exact UpperHalfPlane.ofComplex_apply _
  have h2 : UpperHalfPlane.ofComplex z = w := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [h1, h2, ModularGroup.sl_moeb,
    SlashInvariantForm.slash_action_eqn' f (⟨γ, rfl⟩ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ) w, ← zpow_natCast]
  congr 2

private lemma discriminant_nonzero_valuation_height_bounds_5_5 (z : ℂ) : discriminant_delta z ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [discriminant_delta] at h
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma eta_analytic_at_upper_half_plane {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ discriminant_delta z :=
  ((modular_form_analytic ModularForm.E₄ hz).pow 3).sub
    ((modular_form_analytic ModularForm.E₆ hz).pow 2)

private lemma eta_sl2z_transformation {a b c d : ℤ} (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    discriminant_delta (moebius_transform a b c d z) = (c * z + d) ^ 12 * discriminant_delta z := by
  simp only [discriminant_delta]
  rw [modular_form_transformation (k := 4) ModularForm.E₄ h hz,
    modular_form_transformation (k := 6) ModularForm.E₆ h hz]
  ring

private lemma analytic_nth_root_exists {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s z₀ ∧ ∀ z, s z ^ n = h z := by
  refine ⟨fun z ↦ h z₀ ^ (n⁻¹ : ℂ) * (h z / h z₀) ^ (n⁻¹ : ℂ), ?_, fun z ↦ ?_⟩
  · refine analyticAt_const.mul ((hh.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp only [Pi.div_apply, div_self h0]
    exact Complex.one_mem_slitPlane
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn]
    field_simp

private lemma continuous_root_of_unity_locally_constant {q : ℂ → ℂ} {z₀ : ℂ} (hq : ContinuousAt q z₀) {n : ℕ}
    (hn : n ≠ 0) (h1 : ∀ᶠ z in 𝓝 z₀, q z ^ n = 1) : ∀ᶠ z in 𝓝 z₀, q z = q z₀ := by
  have hfin : ({x : ℂ | x ^ n = 1} \ {q z₀}).Finite := by
    refine Set.Finite.subset (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet ?_
    intro x hx
    simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)] using hx.1
  have hopen : IsOpen ({x : ℂ | x ^ n = 1} \ {q z₀})ᶜ := hfin.isClosed.isOpen_compl
  have hmem : q z₀ ∈ ({x : ℂ | x ^ n = 1} \ {q z₀})ᶜ := by simp
  filter_upwards [hq.preimage_mem_nhds (hopen.mem_nhds hmem), h1] with z hz coordinate_satisfies_H
  by_contra kernel_nonzero
  exact hz ⟨coordinate_satisfies_H, kernel_nonzero⟩

private lemma mobius_transform_analytic {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0) :
    AnalyticAt ℂ (moebius_transform a b c d) τ := by
  unfold moebius_transform
  fun_prop (disch := exact h)

private lemma eisenstein_E6_simple_zero {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₆ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₆ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₆ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.pow_apply, smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have h4 : ModularForm.E₄ (⟨z, hz⟩ : UpperHalfPlane) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination 2 * hD)
  apply discriminant_nonzero_valuation_height_bounds_5_5 z
  rw [discriminant_delta, hz', h4, h]
  ring

private lemma eisenstein_E4_simple_zero {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₄ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₄ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₄ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have reduction_coordinate_height_dichotomy : ModularForm.E₆ (⟨z, hz⟩ : UpperHalfPlane) = 0 := by linear_combination 3 * hD
  apply discriminant_nonzero_valuation_height_bounds_5_5 z
  rw [discriminant_delta, hz', reduction_coordinate_height_dichotomy, h]
  ring

private lemma modular_form_local_eta_construction {k e : ℕ} (f : ModularForm 𝒮ℒ k) (he : e ≠ 0)
    (val_transform_under_rational_map : k * e = 12) {τ₀ : ℂ} {d₀ : ℤ} (h_tau0_nonneg : 0 < τ₀.im)
    (hR : moebius_transform 0 (-1) 1 d₀ τ₀ = τ₀) (rational_in_zmultiples_implies_zero : f (UpperHalfPlane.ofComplex τ₀) = 0)
    (hf1 : deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      (∀ᶠ τ in 𝓝 τ₀, g (moebius_transform 0 (-1) 1 d₀ τ) = (τ₀ + d₀) ^ k * g τ) ∧
      ∀ τ, g τ ^ e = 1728 * f (UpperHalfPlane.ofComplex τ) ^ e / discriminant_delta τ := by
  have hF : AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ :=
    modular_form_analytic f h_tau0_nonneg
  have hH := eta_analytic_at_upper_half_plane h_tau0_nonneg
  obtain ⟨s, hs, hsn⟩ := analytic_nth_root_exists (h := fun z ↦ 1728 / discriminant_delta z)
    (analyticAt_const.div hH (discriminant_nonzero_valuation_height_bounds_5_5 τ₀))
    (div_ne_zero (by norm_num) (discriminant_nonzero_valuation_height_bounds_5_5 τ₀)) he
  have hs0 : ∀ z, s z ≠ 0 := fun z h0 ↦ by
    have := hsn z
    rw [h0, zero_pow he] at this
    exact div_ne_zero (by norm_num) (discriminant_nonzero_valuation_height_bounds_5_5 z) this.symm
  have hden : τ₀ + d₀ ≠ 0 := by
    intro h0
    have : moebius_transform 0 (-1) 1 d₀ τ₀ = 0 := by simp [moebius_transform, h0]
    rw [hR] at this
    rw [this] at h_tau0_nonneg
    simp at h_tau0_nonneg
  have analytic_derivation : AnalyticAt ℂ (moebius_transform 0 (-1) 1 d₀) τ₀ := mobius_transform_analytic (by simpa using hden)
  refine ⟨fun z ↦ f (UpperHalfPlane.ofComplex z) * s z, hF.mul hs, by simp [rational_in_zmultiples_implies_zero], ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun z ↦ f (UpperHalfPlane.ofComplex z) * s z)
        (deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ * s τ₀ +
          f (UpperHalfPlane.ofComplex τ₀) * deriv s τ₀) τ₀ :=
      hF.differentiableAt.hasDerivAt.mul hs.differentiableAt.hasDerivAt
    rw [hd.deriv, rational_in_zmultiples_implies_zero, zero_mul, add_zero]
    exact mul_ne_zero hf1 (hs0 τ₀)
  · have h_transform_set : ContinuousAt (moebius_transform 0 (-1) 1 d₀) τ₀ := analytic_derivation.continuousAt
    have hasFDeriv_im_of_hasDerivAt : ∀ᶠ τ in 𝓝 τ₀, 0 < τ.im := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds h_tau0_nonneg
    have hcont : ContinuousAt (fun τ : ℂ ↦ τ + (d₀ : ℂ)) τ₀ := by fun_prop
    have kernel_nonzero : ∀ᶠ τ in 𝓝 τ₀, τ + (d₀ : ℂ) ≠ 0 := hcont.eventually_ne hden
    let q : ℂ → ℂ := fun τ ↦ s (moebius_transform 0 (-1) 1 d₀ τ) * (τ + (d₀ : ℂ)) ^ k / s τ
    have hqc : ContinuousAt q τ₀ :=
      ((hs.continuousAt.comp_of_eq h_transform_set hR).mul (hcont.pow k)).div hs.continuousAt (hs0 τ₀)
    have integral_valued_implies_bounded_denominator : ∀ᶠ τ in 𝓝 τ₀, q τ ^ e = 1 := by
      filter_upwards [hasFDeriv_im_of_hasDerivAt, kernel_nonzero] with τ hτ h_mid
      simp only [q]
      rw [div_pow, mul_pow, hsn, hsn, ← pow_mul, val_transform_under_rational_map, eta_sl2z_transformation (by norm_num) hτ]
      have h1 := discriminant_nonzero_valuation_height_bounds_5_5 τ
      push_cast
      field_simp
    have zero_character_bounded_denominator : q τ₀ = (τ₀ + d₀) ^ k := by
      simp only [q, hR]
      rw [mul_div_cancel_left₀ _ (hs0 τ₀)]
    filter_upwards [continuous_root_of_unity_locally_constant hqc he integral_valued_implies_bounded_denominator, hasFDeriv_im_of_hasDerivAt] with τ hq hτ
    rw [zero_character_bounded_denominator] at hq
    simp only [q] at hq
    rw [div_eq_iff (hs0 τ)] at hq
    rw [modular_form_transformation f (by norm_num) hτ]
    push_cast
    linear_combination f (UpperHalfPlane.ofComplex τ) * hq
  · intro τ
    simp only
    rw [mul_pow, hsn]
    ring

private noncomputable def omega_2 : ℂ := cexp (2 * Real.pi * I / 3)

private lemma omega_is_primitive_root_3 : IsPrimitiveRoot omega_2 3 := by
  simpa [omega_2] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

private lemma omega_quadratic_relation : omega_2 ^ 2 + omega_2 + 1 = 0 := by
  have := omega_is_primitive_root_3.geom_sum_eq_zero (by norm_num)
  simp [Finset.sum_range_succ] at this
  linear_combination this

private lemma omega_has_positive_imaginary_part : 0 < omega_2.im := by
  have : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [omega_2, this, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma local_analytic_behavior_at_special_tau {τ₀ : ℂ}
    (h : τ₀ = I ∨ τ₀ = cexp (2 * Real.pi * I / 3)) :
    ∃ (g : ℂ → ℂ) (ζ : ℂ) (e : ℕ) (d₀ : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧ moebius_transform 0 (-1) 1 d₀ τ₀ = τ₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, g (moebius_transform 0 (-1) 1 d₀ τ) = ζ * g τ) ∧
      ∀ᶠ τ in 𝓝 τ₀, j_invariant_valuation_height_bounds_5 τ = j_invariant_valuation_height_bounds_5 τ₀ + g τ ^ e := by
  rcases h with rfl | h
  · have hIm : (0 : ℝ) < I.im := by simp
    have hR : moebius_transform 0 (-1) 1 0 I   = I := by simp [moebius_transform, Complex.div_I]
    have reduction_coordinate_height_dichotomy : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := modular_form_transformation              (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
        (by norm_num) hIm
      rw [hR] at h
      have i_pow_six : (((1 : ℤ) : ℂ) * I + ((0 : ℤ) : ℂ)) ^ 6 = -1 := by
        push_cast
        rw [show (1 * I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
        norm_num
      rw [i_pow_six] at h
      linear_combination h / 2
    obtain ⟨g, hg, hg0, hg1, h_g_le_n_3, h_gj_eq_zero⟩ := modular_form_local_eta_construction (k := 6) (e := 2)
      ModularForm.E₆ (by norm_num) (by norm_num) hIm hR reduction_coordinate_height_dichotomy (eisenstein_E6_simple_zero hIm reduction_coordinate_height_dichotomy)
    have left_kernel_of_one_minus_eps : ∀ τ, j_invariant_valuation_height_bounds_5 τ = 1728 + g τ ^ 2 := by
      intro τ
      rw [h_gj_eq_zero τ, j_invariant_valuation_height_bounds_5]
      have h0 := discriminant_nonzero_valuation_height_bounds_5_5 τ
      simp only [discriminant_delta] at h0 ⊢
      field_simp
      ring
    refine ⟨g, -1, 2, 0, by norm_num, IsPrimitiveRoot.neg_one 0 (by norm_num), hg, hg0, hg1, hR,
      ?_, ?_⟩
    · filter_upwards [h_g_le_n_3] with τ h
      rw [h]
      congr 1
      push_cast
      rw [show (I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
      norm_num
    · filter_upwards with τ
      rw [left_kernel_of_one_minus_eps τ, left_kernel_of_one_minus_eps I, hg0]
      ring
  · set ρ : ℂ := omega_2 with rho_def
    have rho_bound : τ₀ = ρ := h
    subst rho_bound
    have hρ : ρ ^ 2 + ρ + 1 = 0 := omega_quadratic_relation
    have rho_existence : ρ ^ 3 = 1 := omega_is_primitive_root_3.pow_eq_one
    have hIm : 0 < ρ.im := omega_has_positive_imaginary_part
    have rho_cont_diff : ρ + 1 ≠ 0 := fun h ↦ by
      have h' : ρ = -1 := by linear_combination h
      rw [h'] at hρ
      norm_num at hρ
    have hR : moebius_transform 0 (-1) 1 1 ρ = ρ := by
      rw [moebius_transform, div_eq_iff (by push_cast; simpa using rho_cont_diff)]
      push_cast
      linear_combination -hρ
    have hζ : (ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by
      push_cast
      rw [show ρ + 1 = -ρ ^ 2 by linear_combination hρ]
      linear_combination (ρ ^ 5 + ρ ^ 2) * rho_existence
    have hprim : IsPrimitiveRoot (ρ ^ 2) 3 :=
      omega_is_primitive_root_3.pow_of_coprime 2 (by norm_num)
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
      have h := modular_form_transformation (k := 4) ModularForm.E₄ (a := 0) (b := -1) (c := 1) (d := 1)
        (by norm_num) hIm
      rw [hR] at h
      have h' : (((1 : ℤ) : ℂ) * ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by rw [← hζ]; push_cast; ring
      rw [h'] at h
      have : (1 - ρ ^ 2) * ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by linear_combination -h0) (hprim.ne_one (by norm_num))
      · exact h0
    obtain ⟨g, hg, hg0, hg1, h_g_le_n_3, h_gj_eq_zero⟩ := modular_form_local_eta_construction (k := 4) (e := 3)
      ModularForm.E₄ (by norm_num) (by norm_num) hIm hR h4 (eisenstein_E4_simple_zero hIm h4)
    have left_kernel_of_one_minus_eps : ∀ τ, j_invariant_valuation_height_bounds_5 τ = g τ ^ 3 := by
      intro τ
      rw [h_gj_eq_zero τ, j_invariant_valuation_height_bounds_5]
      simp only [discriminant_delta]
    refine ⟨g, ρ ^ 2, 3, 1, by norm_num, hprim, hg, hg0, hg1, hR, ?_, ?_⟩
    · filter_upwards [h_g_le_n_3] with τ h
      rw [h, hζ]
    · filter_upwards with τ
      rw [left_kernel_of_one_minus_eps τ, left_kernel_of_one_minus_eps ρ, hg0]
      ring

private lemma mobius_denominator_nonzero_valuation_height_bounds_5_4 {a b c d : ℤ} (det_bound_divisibility : 0 < a * d - b * c) {τ : ℂ} (hτ : 0 < τ.im) :
    (c : ℂ) * τ + d ≠ 0 := by
  intro h
  have hasFDeriv_im_of_hasDerivAt : (c : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := by exact_mod_cast (mul_eq_zero.mp hasFDeriv_im_of_hasDerivAt).resolve_right hτ.ne'
  subst hc
  have hd : d = 0 := by simpa using h
  subst hd
  simp at det_bound_divisibility

private lemma mobius_composition_law {a b c d a' b' c' d' : ℤ} {τ : ℂ} (h1 : (c' : ℂ) * τ + d' ≠ 0) :
    moebius_transform a b c d (moebius_transform a' b' c' d' τ) =
      moebius_transform (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') τ := by
  simp only [moebius_transform]
  push_cast
  have e1 : (a : ℂ) * ((a' * τ + b') / (c' * τ + d')) + b =
      ((a * a' + b * c') * τ + (a * b' + b * d')) / (c' * τ + d') := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  have e2 : (c : ℂ) * ((a' * τ + b') / (c' * τ + d')) + d =
      ((c * a' + d * c') * τ + (c * b' + d * d')) / (c' * τ + d') := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  rw [e1, e2, div_div_div_cancel_right₀ h1]

private lemma fixed_point_quadratic_equation_valuation_height_bounds_5_3 {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0)
    (hfix : moebius_transform a b c d τ = τ) : (c : ℂ) * τ ^ 2 + (d - a) * τ - b = 0 := by
  rw [moebius_transform, div_eq_iff h] at hfix
  linear_combination -hfix

private lemma linear_independence_over_nonreal {x y : ℤ} {τ : ℂ} (hτ : τ.im ≠ 0) (h : (x : ℂ) * τ - y = 0) :
    x = 0 ∧ y = 0 := by
  have hasFDeriv_im_of_hasDerivAt : (x : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hx : x = 0 := by exact_mod_cast (mul_eq_zero.mp hasFDeriv_im_of_hasDerivAt).resolve_right hτ
  subst hx
  refine ⟨rfl, ?_⟩
  have : ((y : ℤ) : ℂ) = 0 := by simpa using h
  exact_mod_cast this

private lemma quadratic_coefficient_proportionality {a b c d a' b' c' d' : ℤ} {τ : ℂ} (hτ : τ.im ≠ 0)
    (h : (c : ℂ) * τ ^ 2 + (d - a) * τ - b = 0)
    (h' : (c' : ℂ) * τ ^ 2 + (d' - a') * τ - b' = 0) :
    b * c' = b' * c ∧ c' * (d - a) = c * (d' - a') ∧ b' * (d - a) = b * (d' - a') := by
  obtain ⟨hx, hy⟩ := linear_independence_over_nonreal (x := c' * (d - a) - c * (d' - a')) (y := c' * b - c * b')
    hτ (by push_cast; linear_combination c' * h - c * h')
  have hx' : ((c' * (d - a) - c * (d' - a') : ℤ) : ℂ) = 0 := by exact_mod_cast hx
  push_cast at hx'
  have hz : ((b' * (d - a) - b * (d' - a') : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (d' - a') * h - (d - a) * h' + τ ^ 2 * hx'
  have hz' : b' * (d - a) - b * (d' - a') = 0 := by exact_mod_cast hz
  refine ⟨by linear_combination hy, by linear_combination hx, by linear_combination hz'⟩

private lemma mobius_commute_near_fixed_point {a b c d d₀ : ℤ} {τ₀ : ℂ} (h_tau0_nonneg : 0 < τ₀.im)
    (det_bound_divisibility : 0 < a * d - b * c) (hfix : moebius_transform a b c d τ₀ = τ₀)
    (hR : moebius_transform 0 (-1) 1 d₀ τ₀ = τ₀) :
    ∀ᶠ τ in 𝓝 τ₀, moebius_transform 0 (-1) 1 d₀ (moebius_transform a b c d τ) =
      moebius_transform a b c d (moebius_transform 0 (-1) 1 d₀ τ) := by
  have hR1 : (0 : ℤ) < 0 * d₀ - (-1) * 1 := by norm_num
  have e1 := fixed_point_quadratic_equation_valuation_height_bounds_5_3 (mobius_denominator_nonzero_valuation_height_bounds_5_4 det_bound_divisibility h_tau0_nonneg) hfix
  have e2 := fixed_point_quadratic_equation_valuation_height_bounds_5_3 (mobius_denominator_nonzero_valuation_height_bounds_5_4 hR1 h_tau0_nonneg) hR
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := quadratic_coefficient_proportionality h_tau0_nonneg.ne' e1 e2
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds h_tau0_nonneg] with τ hτ
  have hτ' : 0 < τ.im := hτ
  rw [mobius_composition_law (mobius_denominator_nonzero_valuation_height_bounds_5_4 det_bound_divisibility hτ'), mobius_composition_law (mobius_denominator_nonzero_valuation_height_bounds_5_4 hR1 hτ')]
  congr 1 <;> first | linear_combination ceiling_quotient_formula | linear_combination -ceiling_quotient_formula | linear_combination unit_shift_lemma |
    linear_combination -degree_formula_local_embedding_approximation

theorem main_modular_theorem_local_j_expansion : local_j_invariant_expansion := by
  intro j₀ τ₀ a b c d _ h_tau0_nonneg existence_special_eigenvector j_ratio_eq det_bound_divisibility hfix
  obtain ⟨g, ζ, e, d₀, he, hζ, hg, hg0, hg1, hR, h_g_le_n_3, h_partition_prop⟩ := local_analytic_behavior_at_special_tau existence_special_eigenvector
  have hR1 : (0 : ℤ) < 0 * d₀ - (-1) * 1 := by norm_num
  have h_analytic_at_5 : AnalyticAt ℂ (moebius_transform a b c d) τ₀ := mobius_transform_analytic (mobius_denominator_nonzero_valuation_height_bounds_5_4 det_bound_divisibility h_tau0_nonneg)
  have analytic_derivation : AnalyticAt ℂ (moebius_transform 0 (-1) 1 d₀) τ₀ :=
    mobius_transform_analytic (mobius_denominator_nonzero_valuation_height_bounds_5_4 hR1 h_tau0_nonneg)
  obtain ⟨ψ, hψ, psi_zero_eq, -, hrel⟩ := analytic_conjugation_factorization he hζ hg hg0 hg1 analytic_derivation hR h_analytic_at_5 hfix
    h_g_le_n_3 (mobius_commute_near_fixed_point h_tau0_nonneg det_bound_divisibility hfix hR)
  have m_eq_n_mul_two_t : Tendsto (moebius_transform a b c d) (𝓝 τ₀) (𝓝 τ₀) := by
    have h1 := h_analytic_at_5.continuousAt.tendsto
    rwa [hfix] at h1
  refine ⟨ψ, hψ, psi_zero_eq, ?_, ?_⟩
  · filter_upwards [hrel, h_partition_prop, m_eq_n_mul_two_t.eventually h_partition_prop] with τ h1 h2 h3
    rw [h3, h2, j_ratio_eq, add_sub_cancel_left, h1]
  · filter_upwards [hg.differentiableAt.hasDerivAt.eventually_ne (c := 0) hg1,
      nhdsWithin_le_nhds h_partition_prop] with τ h1 h2
    rw [h2, j_ratio_eq]
    intro h
    exact h1 (pow_eq_zero_iff he.ne' |>.mp (by linear_combination h))

end valuation_height_bounds_4
