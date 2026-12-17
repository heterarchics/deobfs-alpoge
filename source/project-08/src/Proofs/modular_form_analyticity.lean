module
public import Proofs.analytic_torsion_convergence
public import Proofs.j_invariant_eta
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve Filter Topology Complex
open scoped Classical MatrixGroups ModularForm

noncomputable def special_j_point (j₀ : ℤ) : ℂ :=
  if j₀ = 1728 then Complex.I else Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma modular_form_analytic_at {k : ℤ} (f : ModularForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) z :=
  DifferentiableOn.analyticAt (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma modular_form_sl2_transformation {k : ℕ} (f : ModularForm 𝒮ℒ k) {a b c d : ℤ}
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

private lemma e4_cubed_minus_e6_squared_nonzero (z : ℂ) :
    ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2 ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma analytic_nth_root_exists {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s z₀ ∧ ∀ z, s z ^ n = h z := by
  refine ⟨fun z ↦ h z₀ ^ (n⁻¹ : ℂ) * (h z / h z₀) ^ (n⁻¹ : ℂ), ?_, fun z ↦ ?_⟩
  · refine analyticAt_const.mul ((hh.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp only [Pi.div_apply, div_self h0]
    exact Complex.one_mem_slitPlane
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn]
    field_simp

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
  apply e4_cubed_minus_e6_squared_nonzero z
  rw [hz', h4, h]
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
  apply e4_cubed_minus_e6_squared_nonzero z
  rw [hz', reduction_coordinate_height_dichotomy, h]
  ring

private lemma holomorphic_local_inverse {g : ℂ → ℂ} {τ₀ : ℂ} (hg : AnalyticAt ℂ g τ₀)
    (hg0 : g τ₀ = 0) (hg1 : deriv g τ₀ ≠ 0) :
    ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = τ₀ ∧ ∀ᶠ t in 𝓝 (0 : ℂ), g (τ t) = t := by
  have ha := hg.analyticAt_localInverse hg1
  have hl : hg.hasStrictDerivAt.localInverse _ _ _ hg1 (g τ₀) = τ₀ :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hr := HasStrictDerivAt.eventually_right_inverse hg.hasStrictDerivAt hg1
  rw [hg0] at ha hl hr
  exact ⟨_, ha, hl, hr⟩

private lemma modular_parametrization_near_zero {local_system_index_fintype ideal_restriction : ℕ} (F : ModularForm 𝒮ℒ local_system_index_fintype) (G : ModularForm 𝒮ℒ ideal_restriction)
    (h_norm_ne_zero : local_system_index_fintype ≠ 0) {τ₀ : ℂ} (h_tau0_nonneg : 0 < τ₀.im) (hF : F (UpperHalfPlane.ofComplex τ₀) ≠ 0)
    (hG : G (UpperHalfPlane.ofComplex τ₀) = 0)
    (wronskian_valuation_bounds_2 : deriv (fun w ↦ G (UpperHalfPlane.ofComplex w)) τ₀ ≠ 0) :
    ∃ τ μ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ AnalyticAt ℂ μ 0 ∧ τ 0 = τ₀ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im ∧ μ t ≠ 0 ∧
      μ t ^ local_system_index_fintype * F (UpperHalfPlane.ofComplex (τ t)) = 6 ^ local_system_index_fintype ∧
      μ t ^ ideal_restriction * G (UpperHalfPlane.ofComplex (τ t)) = 6 ^ ideal_restriction * t := by
  have hFa := modular_form_analytic_at F h_tau0_nonneg
  have w_analytic_at := modular_form_analytic_at G h_tau0_nonneg
  obtain ⟨n, hn, hnk⟩ := analytic_nth_root_exists hFa hF h_norm_ne_zero
  have quadratic_form_real_part_nonnegativity : n τ₀ ≠ 0 := fun h ↦ hF (by rw [← hnk τ₀, h, zero_pow h_norm_ne_zero])
  set g : ℂ → ℂ := fun w ↦ G (UpperHalfPlane.ofComplex w) / n w ^ ideal_restriction with def_g_def
  have hga : AnalyticAt ℂ g τ₀ := w_analytic_at.div (hn.pow ideal_restriction) (pow_ne_zero _ quadratic_form_real_part_nonnegativity)
  have hg0 : g τ₀ = 0 := by simp [g, hG]
  have hg1 : deriv g τ₀ ≠ 0 := by
    have hd : HasDerivAt g ((deriv (fun w ↦ G (UpperHalfPlane.ofComplex w)) τ₀ * n τ₀ ^ ideal_restriction -
        G (UpperHalfPlane.ofComplex τ₀) * deriv (fun w ↦ n w ^ ideal_restriction) τ₀) / (n τ₀ ^ ideal_restriction) ^ 2) τ₀ :=
      w_analytic_at.differentiableAt.hasDerivAt.div (hn.pow ideal_restriction).differentiableAt.hasDerivAt
        (pow_ne_zero _ quadratic_form_real_part_nonnegativity)
    rw [hd.deriv, hG, zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero wronskian_valuation_bounds_2 (pow_ne_zero _ quadratic_form_real_part_nonnegativity)) (pow_ne_zero _ (pow_ne_zero _ quadratic_form_real_part_nonnegativity))
  obtain ⟨τ, comm_cond, g_nonzero_tau, h_card_bound_37⟩ := holomorphic_local_inverse hga hg0 hg1
  refine ⟨τ, fun t ↦ 6 / n (τ t), comm_cond,
    analyticAt_const.div (hn.comp_of_eq comm_cond g_nonzero_tau) (by simpa [g_nonzero_tau] using quadratic_form_real_part_nonnegativity), g_nonzero_tau, ?_⟩
  have h_scaling_factor : ContinuousAt τ 0 := comm_cond.continuousAt
  have hasFDeriv_im_of_hasDerivAt : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im := by
    have : ContinuousAt (fun t ↦ (τ t).im) 0 := Complex.continuous_im.continuousAt.comp h_scaling_factor
    exact this.eventually (lt_mem_nhds (by show 0 < (τ 0).im; rw [g_nonzero_tau]; exact h_tau0_nonneg))
  have hnt : ∀ᶠ t in 𝓝 (0 : ℂ), n (τ t) ≠ 0 :=
    (hn.continuousAt.comp_of_eq h_scaling_factor g_nonzero_tau).eventually_ne (by simpa [g_nonzero_tau] using quadratic_form_real_part_nonnegativity)
  filter_upwards [hasFDeriv_im_of_hasDerivAt, hnt, h_card_bound_37] with t ht hnt hgt
  refine ⟨ht, div_ne_zero (by norm_num) hnt, ?_, ?_⟩
  · rw [div_pow, ← hnk (τ t)]
    field_simp
  · rw [div_pow]
    conv_rhs => rw [← hgt]
    simp only [g]
    have : n (τ t) ^ ideal_restriction ≠ 0 := pow_ne_zero _ hnt
    field_simp

private lemma weierstrass_coefficients_at_special_j (t : ℂ) :
    (weierstrass_curve_j0_t 1728 t).c₄ = 1296 ∧ (weierstrass_curve_j0_t 1728 t).c₆ = 46656 * t ∧
      (weierstrass_curve_j0_t 0 t).c₄ = 1296 * t ∧ (weierstrass_curve_j0_t 0 t).c₆ = 46656 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [weierstrass_curve_j0_t, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> norm_num <;> ring

theorem parametrization_at_special_j (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) :
    ∃ τ μ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ AnalyticAt ℂ μ 0 ∧ τ 0 = special_j_point j₀ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im ∧ is_scaled_eisenstein_pair (weierstrass_curve_j0_t j₀ t).c₄ (weierstrass_curve_j0_t j₀ t).c₆
        (UpperHalfPlane.ofComplex (τ t)) (μ t) := by
  rcases hj with rfl | rfl
  ·
    set ρ : ℂ := cexp (2 * Real.pi * I / 3) with rho_def
    have h_prim_root_2 : IsPrimitiveRoot ρ 3 := by
      simpa [rho_def] using Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have hρ : ρ ^ 2 + ρ + 1 = 0 := by
      have := h_prim_root_2.geom_sum_eq_zero (by norm_num)
      simp [Finset.sum_range_succ] at this
      linear_combination this
    have rho_existence : ρ ^ 3 = 1 := h_prim_root_2.pow_eq_one
    have hIm : 0 < ρ.im := by
      have : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
      rw [rho_def, this, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have rho_cont_diff : ρ + 1 ≠ 0 := fun h ↦ by
      have h' : ρ = -1 := by linear_combination h
      rw [h'] at hρ
      norm_num at hρ
    have hR : moebius_transform 0 (-1) 1 1 ρ = ρ := by
      rw [moebius_transform, div_eq_iff (by push_cast; simpa using rho_cont_diff)]
      push_cast
      linear_combination -hρ
    have hprim : IsPrimitiveRoot (ρ ^ 2) 3 := h_prim_root_2.pow_of_coprime 2 (by norm_num)
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
      have h := modular_form_sl2_transformation (k := 4) ModularForm.E₄ (a := 0) (b := -1) (c := 1) (d := 1)
        (by norm_num) hIm
      rw [hR] at h
      have h' : (((1 : ℤ) : ℂ) * ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by
        push_cast
        rw [show 1 * ρ + 1 = -ρ ^ 2 by linear_combination hρ]
        linear_combination (ρ ^ 5 + ρ ^ 2) * rho_existence
      rw [h'] at h
      have : (1 - ρ ^ 2) * ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by linear_combination -h0) (hprim.ne_one (by norm_num))
      · exact h0
    have reduction_coordinate_height_dichotomy : ModularForm.E₆ (UpperHalfPlane.ofComplex ρ) ≠ 0 := by
      intro reduction_coordinate_height_dichotomy
      apply e4_cubed_minus_e6_squared_nonzero ρ
      rw [h4, reduction_coordinate_height_dichotomy]
      ring
    obtain ⟨τ, μ, comm_cond, h_valuation_eq_4, g_nonzero_tau, homogeneous_form_eval_diophantine_approximation_main_2⟩ := modular_parametrization_near_zero ModularForm.E₆ ModularForm.E₄
      (by norm_num) hIm reduction_coordinate_height_dichotomy h4 (eisenstein_E4_simple_zero hIm h4)
    refine ⟨τ, μ, comm_cond, h_valuation_eq_4, by rw [g_nonzero_tau, special_j_point]; simp [rho_def], ?_⟩
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with t ⟨ht, hμ, h_val_ineq_2, h_inv_bound⟩
    obtain ⟨-, -, h_c_sq_bound, h_c6_eq⟩ := weierstrass_coefficients_at_special_j t
    refine ⟨ht, hμ, ?_, ?_⟩
    · rw [h_c_sq_bound, h_inv_bound]; norm_num
    · rw [h_c6_eq, h_val_ineq_2]; norm_num
  ·
    have hIm : (0 : ℝ) < I.im := by simp
    have hR : moebius_transform 0 (-1) 1 0 I = I := by simp [moebius_transform, Complex.div_I]
    have reduction_coordinate_height_dichotomy : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := modular_form_sl2_transformation (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
        (by norm_num) hIm
      rw [hR] at h
      have i_pow_six : (((1 : ℤ) : ℂ) * I + ((0 : ℤ) : ℂ)) ^ 6 = -1 := by
        push_cast
        rw [show (1 * I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
        norm_num
      rw [i_pow_six] at h
      linear_combination h / 2
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex I) ≠ 0 := by
      intro h4
      apply e4_cubed_minus_e6_squared_nonzero I
      rw [h4, reduction_coordinate_height_dichotomy]
      ring
    obtain ⟨τ, μ, comm_cond, h_valuation_eq_4, g_nonzero_tau, homogeneous_form_eval_diophantine_approximation_main_2⟩ := modular_parametrization_near_zero ModularForm.E₄ ModularForm.E₆
      (by norm_num) hIm h4 reduction_coordinate_height_dichotomy (eisenstein_E6_simple_zero hIm reduction_coordinate_height_dichotomy)
    refine ⟨τ, μ, comm_cond, h_valuation_eq_4, by rw [g_nonzero_tau, special_j_point]; simp, ?_⟩
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with t ⟨ht, hμ, h_inv_bound, h_val_ineq_2⟩
    obtain ⟨h_c_sq_bound, h_c6_eq, -, -⟩ := weierstrass_coefficients_at_special_j t
    refine ⟨ht, hμ, ?_, ?_⟩
    · rw [h_c_sq_bound, h_inv_bound]; norm_num
    · rw [h_c6_eq, h_val_ineq_2]; norm_num

end valuation_height_bounds_4
