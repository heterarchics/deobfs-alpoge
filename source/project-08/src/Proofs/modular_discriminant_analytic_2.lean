module
public import Proofs.empty_module_5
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

private lemma mobius_transform_has_deriv {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0) :
    HasDerivAt (moebius_transform a b c d) ((a * d - b * c) / ((c : ℂ) * τ + d) ^ 2) τ := by
  have h1 : HasDerivAt (fun τ : ℂ ↦ (a : ℂ) * τ + b) a τ := by
    simpa using ((hasDerivAt_id τ).const_mul (a : ℂ)).add_const (b : ℂ)
  have h2 : HasDerivAt (fun τ : ℂ ↦ (c : ℂ) * τ + d) c τ := by
    simpa using ((hasDerivAt_id τ).const_mul (c : ℂ)).add_const (d : ℂ)
  convert h1.div h2 h using 1
  · funext x
    simp [moebius_transform]
  · ring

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

private lemma linear_nonvanishing_eventually {c d z₀ : ℂ} (h : c * z₀ + d ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, c * z + d ≠ 0 :=
  (by fun_prop : ContinuousAt (fun z : ℂ ↦ c * z + d) z₀).eventually_ne h

theorem main_construction_theorem_valuation_height_bounds_5 {p : ℕ} {j₀ : ℤ} {u : ℂ} (hp : p.Prime)
    (hu : cm_point_condition p j₀ u) :
    ∃ (g R : ℂ → ℂ) (τ₀ ζ : ℂ) (e : ℕ) (a b c d : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      0 < τ₀.im ∧ a * d - b * c = p ∧ AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      AnalyticAt ℂ R τ₀ ∧ R τ₀ = τ₀ ∧ moebius_transform a b c d τ₀ = τ₀ ∧
      deriv (moebius_transform a b c d) τ₀ ^ e = u ∧ (∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) ∧
      (∀ᶠ τ in 𝓝 τ₀, R (moebius_transform a b c d τ) = moebius_transform a b c d (R τ)) ∧
      ∀ᶠ τ in 𝓝 τ₀, j_invariant_valuation_height_bounds_5 τ = j₀ + g τ ^ e := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨a, b, θ, ⟨rfl, hθ, hab, hu⟩ | ⟨rfl, hθ, hab, hu⟩⟩ := hu
  · obtain ⟨β, hβ, h_norm_sq_2⟩ : ∃ β : ℤ, (β : ℂ) * I = b * θ ∧ β ^ 2 = b ^ 2 := by
      have h : (θ - I) * (θ + I) = 0 := by linear_combination hθ - I_sq
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨b, by rw [sub_eq_zero.mp h], rfl⟩
      · exact ⟨-b, by rw [eq_neg_of_add_eq_zero_left h]; push_cast; ring, by ring⟩
    rw [← hβ] at hu
    have det_bound_divisibility : a * a - β * (-β) = (p : ℤ) := by linear_combination hab + h_norm_sq_2
    set D : ℂ := ((-β : ℤ) : ℂ) * I + (a : ℤ) with h_disc_eq
    have h_p_eq_decomp : (p : ℂ) = (a + β * I) * D := by
      have : ((a * a - β * (-β) : ℤ) : ℂ) = p := by exact_mod_cast det_bound_divisibility
      push_cast at this
      rw [h_disc_eq]
      push_cast
      linear_combination -this + (β : ℂ) ^ 2 * I_sq
    have hP : (a : ℂ) + β * I ≠ 0 := fun h ↦ hp0 (by rw [h_p_eq_decomp, h, zero_mul])
    have hD : D ≠ 0 := fun h ↦ hp0 (by rw [h_p_eq_decomp, h, mul_zero])
    rw [h_p_eq_decomp] at hu
    have h_coeff_mul_inv : u * D ^ 2 = ((a : ℂ) + β * I) ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 2 hP) (by linear_combination hu)
    have hIm : (0 : ℝ) < I.im := by simp
    have hR : moebius_transform 0 (-1) 1 0 I = I := by simp [moebius_transform, Complex.div_I]
    have reduction_coordinate_height_dichotomy : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := modular_form_transformation (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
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
    have h_mem_ideal_2 : ((-β : ℤ) : ℂ) * I + (a : ℤ) ≠ 0 := hD
    have hAI : (a : ℂ) * I + β ≠ 0 := by
      rw [show (a : ℂ) * I + β = I * D by rw [h_disc_eq]; push_cast; linear_combination (β : ℂ) * I_sq]
      exact mul_ne_zero I_ne_zero hD
    refine ⟨g, moebius_transform 0 (-1) 1 0, I, -1, 2, a, β, -β, a, by norm_num,
      IsPrimitiveRoot.neg_one 0 (by norm_num), hIm, det_bound_divisibility, hg, hg0, hg1,
      mobius_transform_analytic (by simp), hR, ?_, ?_, ?_, ?_, ?_⟩
    · rw [moebius_transform, div_eq_iff h_mem_ideal_2]
      push_cast
      linear_combination (β : ℂ) * I_sq
    · rw [(mobius_transform_has_deriv h_mem_ideal_2).deriv]
      have hN : ((a : ℤ) : ℂ) * ((a : ℤ) : ℂ) - ((β : ℤ) : ℂ) * ((-β : ℤ) : ℂ) = p := by
        exact_mod_cast det_bound_divisibility
      rw [hN, ← h_disc_eq, h_p_eq_decomp, show (a + β * I) * D / D ^ 2 = (a + β * I) / D by field_simp,
        div_pow, div_eq_iff (pow_ne_zero 2 hD)]
      linear_combination -h_coeff_mul_inv
    · filter_upwards [h_g_le_n_3] with τ h
      rw [h]
      congr 1
      push_cast
      rw [show (I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
      norm_num
    · have h1 : ∀ᶠ τ in 𝓝 I, τ ≠ 0 := continuousAt_id.eventually_ne I_ne_zero
      have h2 : ∀ᶠ τ in 𝓝 I, ((-β : ℤ) : ℂ) * τ + (a : ℤ) ≠ 0 := linear_nonvanishing_eventually h_mem_ideal_2
      have h3 : ∀ᶠ τ in 𝓝 I, (a : ℂ) * τ + β ≠ 0 := linear_nonvanishing_eventually hAI
      filter_upwards [h1, h2, h3] with τ h1 h2 h3
      push_cast at h2 ⊢
      have h_g3_fixed : (β : ℂ) + a * τ ≠ 0 := by rw [add_comm]; exact h3
      have h2' : (a : ℂ) - τ * β ≠ 0 := fun h ↦ by
        apply h2
        linear_combination h
      have h4 : (a : ℂ) + β * τ⁻¹ ≠ 0 := by
        rw [show (a : ℂ) + β * τ⁻¹ = (a * τ + β) / τ by field_simp]
        exact div_ne_zero h3 h1
      have key : ((0 : ℂ) * ((a * τ + β) / (-β * τ + a)) + -1) /
            (1 * ((a * τ + β) / (-β * τ + a)) + 0) =
          (a * (-1 / τ) + β) / (-β * (-1 / τ) + a) := by
        have hm0 : ((a : ℂ) * τ + β) / (-β * τ + a) ≠ 0 := div_ne_zero h3 h2
        rw [show (a : ℂ) * (-1 / τ) + β = (β * τ - a) / τ by field_simp; ring,
          show -(β : ℂ) * (-1 / τ) + a = (a * τ + β) / τ by field_simp; ring,
          div_div_div_cancel_right₀ h1, zero_mul, zero_add, one_mul, add_zero,
          div_eq_div_iff hm0 h3, mul_div_assoc', eq_div_iff h2]
        ring
      simp only [moebius_transform]
      push_cast
      simpa using key
    · filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hIm] with τ hτ
      rw [h_gj_eq_zero τ, j_invariant_valuation_height_bounds_5]
      have h0 := discriminant_nonzero_valuation_height_bounds_5_5 τ
      simp only [discriminant_delta] at h0 ⊢
      push_cast
      field_simp
      ring
  · set ρ : ℂ := omega_2 with rho_def
    have hρ : ρ ^ 2 + ρ + 1 = 0 := omega_quadratic_relation
    have rho_existence : ρ ^ 3 = 1 := omega_is_primitive_root_3.pow_eq_one
    have hIm : 0 < ρ.im := omega_has_positive_imaginary_part
    obtain ⟨x, y, hxy, det_bound_divisibility⟩ : ∃ x y : ℤ, (x : ℂ) - y * ρ = a + b * θ ∧
        x * (x + y) - (-y) * y = (p : ℤ) := by
      have h : (θ - ρ) * (θ + 1 + ρ) = 0 := by linear_combination hθ - hρ
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨a, -b, by rw [sub_eq_zero.mp h]; push_cast; ring, by linear_combination hab⟩
      · exact ⟨a - b, b, by rw [show θ = -1 - ρ by linear_combination h]; push_cast; ring,
          by linear_combination hab⟩
    rw [← hxy] at hu
    set α : ℂ := ((y : ℤ) : ℂ) * ρ + ((x + y : ℤ) : ℂ) with adjoin_def
    have p_decomp : (p : ℂ) = α * (x - y * ρ) := by
      have : ((x * (x + y) - (-y) * y : ℤ) : ℂ) = p := by exact_mod_cast det_bound_divisibility
      push_cast at this
      rw [adjoin_def]
      push_cast
      linear_combination -this + (y : ℂ) ^ 2 * hρ
    have hP : (x : ℂ) - y * ρ ≠ 0 := fun h ↦ hp0 (by rw [p_decomp, h, mul_zero])
    have hα : α ≠ 0 := fun h ↦ hp0 (by rw [p_decomp, h, zero_mul])
    rw [p_decomp] at hu
    have h_cube_expand : u * α ^ 3 = ((x : ℂ) - y * ρ) ^ 3 :=
      mul_left_cancel₀ (pow_ne_zero 3 hP) (by linear_combination hu)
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
    have alpha_ne_zero : ((y : ℤ) : ℂ) * ρ + ((x + y : ℤ) : ℂ) ≠ 0 := hα
    have hB : ((x + y : ℤ) : ℂ) * ρ + (x : ℤ) ≠ 0 := by
      rw [show ((x + y : ℤ) : ℂ) * ρ + (x : ℤ) = α * (ρ + 1) by
        rw [adjoin_def]; push_cast; linear_combination (-(y : ℂ)) * hρ]
      exact mul_ne_zero hα rho_cont_diff
    refine ⟨g, moebius_transform 0 (-1) 1 1, ρ, ρ ^ 2, 3, x, -y, y, x + y, by norm_num, hprim, hIm, det_bound_divisibility,
      hg, hg0, hg1, mobius_transform_analytic (by push_cast; simpa using rho_cont_diff), hR, ?_, ?_, ?_, ?_, ?_⟩
    · rw [moebius_transform, div_eq_iff alpha_ne_zero]
      push_cast
      linear_combination (-(y : ℂ)) * hρ
    · rw [(mobius_transform_has_deriv alpha_ne_zero).deriv]
      have hN : ((x : ℤ) : ℂ) * ((x + y : ℤ) : ℂ) - ((-y : ℤ) : ℂ) * ((y : ℤ) : ℂ) = p := by
        exact_mod_cast det_bound_divisibility
      rw [hN, ← adjoin_def, p_decomp,
        show α * ((x : ℂ) - y * ρ) / α ^ 2 = ((x : ℂ) - y * ρ) / α by field_simp, div_pow,
        div_eq_iff (pow_ne_zero 3 hα)]
      linear_combination -h_cube_expand
    · filter_upwards [h_g_le_n_3] with τ h
      rw [h, hζ]
    · have h1 : ∀ᶠ τ in 𝓝 ρ, (1 : ℂ) * τ + 1 ≠ 0 := linear_nonvanishing_eventually (by simpa using rho_cont_diff)
      have h2 : ∀ᶠ τ in 𝓝 ρ, ((y : ℤ) : ℂ) * τ + ((x + y : ℤ) : ℂ) ≠ 0 := linear_nonvanishing_eventually alpha_ne_zero
      have h3 : ∀ᶠ τ in 𝓝 ρ, ((x + y : ℤ) : ℂ) * τ + (x : ℤ) ≠ 0 := linear_nonvanishing_eventually hB
      filter_upwards [h1, h2, h3] with τ h1 h2 h3
      rw [one_mul] at h1
      push_cast at h2 h3
      have key : ((0 : ℂ) * ((x * τ + -y) / (y * τ + (x + y))) + -1) /
            (1 * ((x * τ + -y) / (y * τ + (x + y))) + 1) =
          (x * (-1 / (τ + 1)) + -y) / (y * (-1 / (τ + 1)) + (x + y)) := by
        rw [show (x : ℂ) * (-1 / (τ + 1)) + -y = -(y * τ + (x + y)) / (τ + 1) by field_simp; ring,
          show (y : ℂ) * (-1 / (τ + 1)) + (x + y) = ((x + y) * τ + x) / (τ + 1) by
            field_simp; ring,
          div_div_div_cancel_right₀ h1, zero_mul, zero_add, one_mul, div_add_one h2,
          show (x : ℂ) * τ + -y + (y * τ + (x + y)) = (x + y) * τ + x by ring,
          div_div_eq_mul_div]
        ring
      simp only [moebius_transform]
      push_cast
      simpa using key
    · filter_upwards with τ
      rw [h_gj_eq_zero τ, j_invariant_valuation_height_bounds_5]
      simp only [discriminant_delta]
      push_cast
      ring

end valuation_height_bounds_4
