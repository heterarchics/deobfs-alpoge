import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace second_derivative_algebra_and_integration

open MeasureTheory Filter Topology Set Complex
open scoped ContDiff ComplexConjugate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation pderiv_addMonoidHom complex_holomorphic_derivative pigeonhole_large_coordinate compact_support_test_function)

variable {n : ℕ}

theorem computable_quadratic_expression {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : complex_vector_main_multivariable_approximation n → F} {y : complex_vector_main_multivariable_approximation n}
    (h : ContDiffAt ℝ 2 f y) :
    (∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z) ∧ DifferentiableAt ℝ (fderiv ℝ f) y := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  · exact (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

theorem local_congruence_quadratic_defect_and_norm_estimates {f g : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (h : f =ᶠ[𝓝 y] g) (v : complex_vector_main_multivariable_approximation n) :
    complex_hessian_quadratic_form_main_multivariable_approximation f y v = complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  unfold main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation
  rw [h.fderiv.fderiv_eq]

theorem quadratic_defect_additive {f g : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : complex_vector_main_multivariable_approximation n) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z + g z) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v + complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  obtain ⟨hf1, hf2⟩ := computable_quadratic_expression hf
  obtain ⟨hg1, hg2⟩ := computable_quadratic_expression hg
  have e : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.add b.hasFDerivAt).fderiv
  unfold main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z + fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv]
  simp only [add_apply]
  ring

theorem quadratic_defect_subtractive {f g : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : complex_vector_main_multivariable_approximation n) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z - g z) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v - complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  obtain ⟨hf1, hf2⟩ := computable_quadratic_expression hf
  obtain ⟨hg1, hg2⟩ := computable_quadratic_expression hg
  have e : fderiv ℝ (fun z => f z - g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z - fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.sub b.hasFDerivAt).fderiv
  unfold main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z - fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.sub hg2.hasFDerivAt).fderiv]
  simp only [sub_apply]
  ring

theorem second_form_quadratic_scaling {f : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (hf : ContDiffAt ℝ 2 f y) (c : ℝ)
    (v : complex_vector_main_multivariable_approximation n) : complex_hessian_quadratic_form_main_multivariable_approximation (fun z => c * f z) y v = c * complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  obtain ⟨hf1, hf2⟩ := computable_quadratic_expression hf
  have e : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [hf1] with z a
    exact (a.hasFDerivAt.const_mul c).fderiv
  unfold main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => c • fderiv ℝ f z) _ y from
    hf2.hasFDerivAt.const_smul c).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem second_deriv_const_zero (c : ℝ) (y v : complex_vector_main_multivariable_approximation n) : complex_hessian_quadratic_form_main_multivariable_approximation (fun _ => c) y v = 0 := by
  unfold main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation
  simp

theorem second_deriv_product_rule {f g : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : complex_vector_main_multivariable_approximation n) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z * g z) y v = f y * complex_hessian_quadratic_form_main_multivariable_approximation g y v + complex_hessian_quadratic_form_main_multivariable_approximation f y v * g y +
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  obtain ⟨hf1, hf2⟩ := computable_quadratic_expression hf
  obtain ⟨hg1, hg2⟩ := computable_quadratic_expression hg
  have e : fderiv ℝ (fun z => f z * g z) =ᶠ[𝓝 y]
      fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.mul b.hasFDerivAt).fderiv
  have d : HasFDerivAt (fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z) _ y :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.smul hg2.hasFDerivAt).add
    ((hg.differentiableAt (by simp)).hasFDerivAt.smul hf2.hasFDerivAt)
  unfold main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation
  rw [e.fderiv_eq, d.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem complexified_derivative_formula (f : complex_vector_main_multivariable_approximation n → ℝ) (y v : complex_vector_main_multivariable_approximation n) :
    complex_derivative_of_real f y v = ((fderiv ℝ f y v : ℂ) - I * (fderiv ℝ f y (I • v) : ℂ)) / 2 := by
  have key : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) := by
    by_cases h : DifferentiableAt ℝ f y
    · exact (ofRealCLM.hasFDerivAt.comp y h.hasFDerivAt).fderiv
    · have h' : ¬ DifferentiableAt ℝ (fun z => (f z : ℂ)) y := fun h' => h (by
        have := reCLM.differentiableAt.comp y h'
        convert this using 1
        funext z
        simp)
      rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']
      simp
  simp only [complex_derivative_of_real, main_multivariable_approximation.pderiv_addMonoidHom, key, ContinuousLinearMap.comp_apply, ofRealCLM_apply]

theorem complexified_derivative_inner_product (f g : complex_vector_main_multivariable_approximation n → ℝ) (y v : complex_vector_main_multivariable_approximation n) :
    2 * (complex_derivative_of_real f y v * conj (complex_derivative_of_real g y v)).re =
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  rw [complexified_derivative_formula, complexified_derivative_formula]
  simp [Complex.mul_re, Complex.mul_im, map_ofNat]
  ring

theorem second_deriv_bound (f : complex_vector_main_multivariable_approximation n → ℝ) (y v : complex_vector_main_multivariable_approximation n) :
    |complex_hessian_quadratic_form_main_multivariable_approximation f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 := by
  unfold main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation
  set A := fderiv ℝ (fderiv ℝ f) y
  have hI : ‖(I • v : complex_vector_main_multivariable_approximation n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 : |A v v| ≤ ‖A‖ * ‖v‖ ^ 2 := by
    calc |A v v| = ‖A v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ * ‖v‖ * ‖v‖ := A.le_opNorm₂ v v
      _ = _ := by ring
  have h2 : |A (I • v) (I • v)| ≤ ‖A‖ * ‖v‖ ^ 2 := by
    calc |A (I • v) (I • v)| = ‖A (I • v) (I • v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ * ‖I • v‖ * ‖I • v‖ := A.le_opNorm₂ _ _
      _ = _ := by rw [hI]; ring
  have hp : 0 ≤ ‖A‖ * ‖v‖ ^ 2 := by positivity
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem complex_second_deriv_fderiv {g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (hg : DifferentiableAt ℝ (fderiv ℝ g) y)
    (u w : complex_vector_main_multivariable_approximation n) : fderiv ℝ (fun z => complex_holomorphic_derivative g z u) y w =
      (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
  have h1 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
  have h2 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const (I • u) y)
  have h : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u))) _ y :=
    (h1.add (h2.const_mul I)).const_mul _
  have e : (fun z => complex_holomorphic_derivative g z u) =
      fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) := by
    funext z
    simp only [main_multivariable_approximation.complex_holomorphic_derivative]
    ring
  rw [e, h.fderiv]
  simp
  ring

theorem complex_second_deriv_symmetry {g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (hg : ContDiffAt ℝ 2 g y) (u v : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative (fun z => complex_holomorphic_derivative g z u) y v = complex_holomorphic_derivative (fun z => complex_holomorphic_derivative g z v) y u := by
  have hs := hg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd := (computable_quadratic_expression hg).2
  show (fderiv ℝ (fun z => complex_holomorphic_derivative g z u) y v + I * fderiv ℝ (fun z => complex_holomorphic_derivative g z u) y (I • v)) / 2 =
    (fderiv ℝ (fun z => complex_holomorphic_derivative g z v) y u + I * fderiv ℝ (fun z => complex_holomorphic_derivative g z v) y (I • u)) / 2
  rw [complex_second_deriv_fderiv hd, complex_second_deriv_fderiv hd, complex_second_deriv_fderiv hd, complex_second_deriv_fderiv hd]
  rw [hs.eq u v, hs.eq u (I • v), hs.eq (I • u) v, hs.eq (I • u) (I • v)]
  ring

theorem complexified_derivative_add {f g : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : complex_vector_main_multivariable_approximation n) :
    complex_derivative_of_real (fun z => f z + g z) y v = complex_derivative_of_real f y v + complex_derivative_of_real g y v := by
  rw [complexified_derivative_formula, complexified_derivative_formula, complexified_derivative_formula, (show HasFDerivAt (fun z => f z + g z) _ y from
    hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  simp
  ring

theorem complexified_derivative_congr {f g : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (h : f =ᶠ[𝓝 y] g) (v : complex_vector_main_multivariable_approximation n) :
    complex_derivative_of_real f y v = complex_derivative_of_real g y v := by
  rw [complexified_derivative_formula, complexified_derivative_formula, h.fderiv_eq]

theorem derivation_defect_add {τ₁ τ₂ : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (h1 : ContDiffAt ℝ 2 τ₁ y)
    (h2 : ContDiffAt ℝ 2 τ₂ y) (φ : complex_vector_main_multivariable_approximation n → ℝ) (a : complex_vector_main_multivariable_approximation n) (b : ℂ) :
    log_matrix_defect (τ₁ + τ₂) φ y a b = log_matrix_defect τ₁ φ y a b + log_matrix_defect τ₂ φ y a b := by
  have hl := quadratic_defect_additive h1 h2 a
  have hr := complexified_derivative_add (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp)) a
  simp only [log_matrix_defect, Pi.add_apply]
  rw [show (τ₁ + τ₂ : complex_vector_main_multivariable_approximation n → ℝ) = fun z => τ₁ z + τ₂ z from rfl, hl, hr]
  simp only [map_add, mul_add, Complex.add_re]
  ring

theorem defect_zero_zero (φ : complex_vector_main_multivariable_approximation n → ℝ) (y a : complex_vector_main_multivariable_approximation n) (b : ℂ) : log_matrix_defect 0 φ y a b = 0 := by
  have hl : complex_hessian_quadratic_form_main_multivariable_approximation (0 : complex_vector_main_multivariable_approximation n → ℝ) y a = 0 := second_deriv_const_zero 0 y a
  simp [log_matrix_defect, hl, complexified_derivative_formula]

theorem sum_linearity_second_derivative_algebra_and_integration (k : ℕ) (t : Fin k → complex_vector_main_multivariable_approximation n → ℝ) (φ : complex_vector_main_multivariable_approximation n → ℝ) (y a : complex_vector_main_multivariable_approximation n)
    (b : ℂ) (h : ∀ i, ContDiffAt ℝ 2 (t i) y) :
    log_matrix_defect (∑ i, t i) φ y a b = ∑ i, log_matrix_defect (t i) φ y a b := by
  induction k with
  | zero => simp [defect_zero_zero]
  | succ k ih =>
    have hs : ContDiffAt ℝ 2 (∑ i : Fin k, t i.succ) y := by
      rw [Finset.sum_fn]
      exact ContDiffAt.sum fun i _ => h i.succ
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, derivation_defect_add (h 0) hs,
      ih (fun i => t i.succ) fun i => h i.succ]

theorem local_congruence_second_derivative_algebra_and_integration {τ τ' φ φ' : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (hτ : τ =ᶠ[𝓝 y] τ')
    (hφ : φ =ᶠ[𝓝 y] φ') (a : complex_vector_main_multivariable_approximation n) (b : ℂ) : log_matrix_defect τ φ y a b = log_matrix_defect τ' φ' y a b := by
  simp only [log_matrix_defect]
  rw [hτ.eq_of_nhds, hφ.eq_of_nhds, local_congruence_quadratic_defect_and_norm_estimates hτ, local_congruence_quadratic_defect_and_norm_estimates hφ, complexified_derivative_congr hτ]

theorem fderiv_zero_of_vanishing_near_point {f : complex_vector_main_multivariable_approximation n → ℂ} {z : complex_vector_main_multivariable_approximation n} (h : f =ᶠ[𝓝 z] 0) : fderiv ℝ f z = 0 := by
  rw [h.fderiv_eq]
  exact fderiv_const_apply (0 : ℂ)

theorem continuous_of_zero_outside_closed {F : complex_vector_main_multivariable_approximation n → ℂ} {K O : Set (complex_vector_main_multivariable_approximation n)} (hK : IsClosed K) (h_k_prop : K ⊆ O)
    (hF : ∀ z ∈ O, ContinuousAt F z) (h0 : ∀ z ∉ K, F z = 0) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ O
  · exact hF z hz
  · have z_in_closed_ball : z ∉ K := fun h => hz (h_k_prop h)
    have e : (fun _ => (0 : ℂ)) =ᶠ[𝓝 z] F := by
      filter_upwards [hK.isOpen_compl.mem_nhds z_in_closed_ball] with w hw
      exact (h0 w hw).symm
    exact continuousAt_const.congr e

theorem complex_directional_derivative {O : Set (complex_vector_main_multivariable_approximation n)} {θ : complex_vector_main_multivariable_approximation n → ℂ} (hθ : compact_support_test_function O θ) (c : ℂ) (v : complex_vector_main_multivariable_approximation n) :
    compact_support_test_function O (fun z => (fderiv ℝ θ z v + c * fderiv ℝ θ z (I • v)) / 2) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hD := (contDiff_infty_iff_fderiv.mp h1).2
  have hsub : Function.support (fun z => (fderiv ℝ θ z v + c * fderiv ℝ θ z (I • v)) / 2) ⊆
      Function.support (fderiv ℝ θ) := by
    intro z hz h
    rw [Function.mem_support] at hz
    apply hz
    simp [h]
  refine ⟨?_, (h2.fderiv ℝ).mono hsub, (closure_mono hsub).trans
    ((tsupport_fderiv_subset ℝ).trans h3)⟩
  exact ((hD.clm_apply contDiff_const).add
    (contDiff_const.mul (hD.clm_apply contDiff_const))).div_const 2

theorem integrable_fderiv_compact_support {h : complex_vector_main_multivariable_approximation n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : complex_vector_main_multivariable_approximation n) : Integrable (fun z => fderiv ℝ h z w) :=
  ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ w)

theorem integral_fderiv_compact_support_zero {h : complex_vector_main_multivariable_approximation n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : complex_vector_main_multivariable_approximation n) : ∫ z, fderiv ℝ h z w = 0 := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℂ)) (g := h) (v := w) (by simp) (by simpa using integrable_fderiv_compact_support hc hs w)
    (by simpa using hc.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => hc.differentiable (by simp) x)
  simpa using this

theorem integral_complex_combo_fderiv_zero {h : complex_vector_main_multivariable_approximation n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (c : ℂ)
    (v : complex_vector_main_multivariable_approximation n) : ∫ z, (fderiv ℝ h z v + c * fderiv ℝ h z (I • v)) / 2 = 0 := by
  rw [integral_div, integral_add (integrable_fderiv_compact_support hc hs v) ((integrable_fderiv_compact_support hc hs _).const_mul c),
    integral_const_mul, integral_fderiv_compact_support_zero hc hs, integral_fderiv_compact_support_zero hc hs]
  simp

theorem integration_by_parts_operator {O : Set (complex_vector_main_multivariable_approximation n)} {g θ : complex_vector_main_multivariable_approximation n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : compact_support_test_function O θ) (D : (complex_vector_main_multivariable_approximation n → ℂ) → complex_vector_main_multivariable_approximation n → ℂ)
    (h0 : ∀ f z, fderiv ℝ f z = 0 → D f z = 0) (hint : ∫ z, D (fun z => g z * θ z) z = 0)
    (H_product_rule : ∀ z ∈ O, D (fun z => g z * θ z) z = g z * D θ z + D g z * θ z)
    (hcg : ∀ z ∈ O, ContinuousAt (D g) z) (h_cont_diff_10 : Continuous (D θ)) :
    ∫ y in O, g y * D θ y = -∫ y in O, D g y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have ev : ∀ z ∉ tsupport θ, θ =ᶠ[𝓝 z] 0 := fun z hz => notMem_tsupport_iff_eventuallyEq.mp hz
  have hA : ∀ z ∉ tsupport θ, g z * D θ z = 0 := fun z hz => by
    rw [h0 θ z (fderiv_zero_of_vanishing_near_point (ev z hz)), mul_zero]
  have hB : ∀ z ∉ tsupport θ, D g z * θ z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hP : ∀ z ∉ tsupport θ, D (fun z => g z * θ z) z = 0 := fun z hz => by
    refine h0 _ z (fderiv_zero_of_vanishing_near_point ?_)
    filter_upwards [ev z hz] with w hw
    simp [hw]
  have iA : Integrable (fun z => g z * D θ z) :=
    (continuous_of_zero_outside_closed (isClosed_tsupport θ) h3 (fun z hz =>
      (hg.continuousOn.continuousAt (hO.mem_nhds hz)).mul h_cont_diff_10.continuousAt) hA
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hA)
  have identity_in_set : Integrable (fun z => D g z * θ z) :=
    (continuous_of_zero_outside_closed (isClosed_tsupport θ) h3 (fun z hz =>
      (hcg z hz).mul h1.continuous.continuousAt) hB
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hB)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hA z (fun h => hz (h3 h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hB z (fun h => hz (h3 h)))]
  have sum : (∫ z, g z * D θ z) + ∫ z, D g z * θ z = 0 := by
    rw [← integral_add iA identity_in_set, ← hint]
    congr 1
    funext z
    by_cases hz : z ∈ O
    · rw [H_product_rule z hz]
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      rw [hA z hz', hB z hz', hP z hz', add_zero]
  exact eq_neg_of_add_eq_zero_left sum

theorem closure_and_parts (weighted_summable_submodule : directional_derivative_properties) {O : Set (complex_vector_main_multivariable_approximation n)} {g θ : complex_vector_main_multivariable_approximation n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : compact_support_test_function O θ) (v : complex_vector_main_multivariable_approximation n) :
    compact_support_test_function O (fun z => g z * θ z) ∧ compact_support_test_function O (fun z => conj (θ z)) ∧
    compact_support_test_function O (fun z => pderiv_addMonoidHom θ z v) ∧ compact_support_test_function O (fun z => complex_holomorphic_derivative θ z v) ∧
    ∫ y in O, g y * pderiv_addMonoidHom θ y v = -∫ y in O, pderiv_addMonoidHom g y v * θ y ∧
    ∫ y in O, g y * complex_holomorphic_derivative θ y v = -∫ y in O, complex_holomorphic_derivative g y v * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have scaled_product_param : ∀ f : complex_vector_main_multivariable_approximation n → ℂ, (fun z => pderiv_addMonoidHom f z v) =
      fun z => (fderiv ℝ f z v + (-I) * fderiv ℝ f z (I • v)) / 2 := fun f => by
    funext z
    simp only [main_multivariable_approximation.pderiv_addMonoidHom]
    ring
  have eB : ∀ f : complex_vector_main_multivariable_approximation n → ℂ, (fun z => complex_holomorphic_derivative f z v) =
      fun z => (fderiv ℝ f z v + I * fderiv ℝ f z (I • v)) / 2 := fun f => rfl
  have cubic_expansion_param : compact_support_test_function O (fun z => pderiv_addMonoidHom θ z v) := by
    rw [scaled_product_param]
    exact complex_directional_derivative ⟨h1, h2, h3⟩ (-I) v
  have span_power_bound_via_derivative : compact_support_test_function O (fun z => complex_holomorphic_derivative θ z v) := by
    rw [eB]
    exact complex_directional_derivative ⟨h1, h2, h3⟩ I v
  have eval_zero_iff : compact_support_test_function O (fun z => g z * θ z) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, h2.mul_left, tsupport_mul_subset_right.trans h3⟩
    by_cases hz : z ∈ O
    · exact (hg.contDiffAt (hO.mem_nhds hz)).mul h1.contDiffAt
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz'] with w hw
      simp [hw]
  have theta_diff_in_valuation_subring : compact_support_test_function O (fun z => conj (θ z)) :=
    ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _),
      (tsupport_comp_subset (map_zero _) θ).trans h3⟩
  have hP1 : ContDiff ℝ 1 (fun z => g z * θ z) := eval_zero_iff.1.of_le (by simp)
  have dg : ∀ z ∈ O, DifferentiableAt ℝ g z := fun z hz =>
    (hg.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  have h_total_degree_4 : ∀ z, DifferentiableAt ℝ θ z := fun z => h1.differentiable (by simp) z
  refine ⟨eval_zero_iff, theta_diff_in_valuation_subring, cubic_expansion_param, span_power_bound_via_derivative, ?_, ?_⟩
  · refine integration_by_parts_operator hO hg ⟨h1, h2, h3⟩ (fun f z => pderiv_addMonoidHom f z v)
      (fun f z h => by simp [main_multivariable_approximation.pderiv_addMonoidHom, h]) ?_
      (fun z hz => (weighted_summable_submodule.ring n g θ z v (dg z hz) (h_total_degree_4 z)).2.2.2.2.1)
      (fun z hz => (weighted_summable_submodule.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).1.continuousAt)
      cubic_expansion_param.1.continuous
    have := integral_complex_combo_fderiv_zero hP1 eval_zero_iff.2.1 (-I) v
    rw [← this, ← scaled_product_param]
  · refine integration_by_parts_operator hO hg ⟨h1, h2, h3⟩ (fun f z => complex_holomorphic_derivative f z v)
      (fun f z h => by simp [main_multivariable_approximation.complex_holomorphic_derivative, h]) ?_
      (fun z hz => (weighted_summable_submodule.ring n g θ z v (dg z hz) (h_total_degree_4 z)).2.2.2.2.2)
      (fun z hz => (weighted_summable_submodule.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).2.continuousAt)
      span_power_bound_via_derivative.1.continuous
    exact integral_complex_combo_fderiv_zero hP1 eval_zero_iff.2.1 I v

end second_derivative_algebra_and_integration

theorem second_derivative_algebra_and_integration : first_implies_second := by
  intro weighted_summable_submodule
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f g c y v hf hg
    refine ⟨second_derivative_algebra_and_integration.quadratic_defect_additive hf hg v, second_derivative_algebra_and_integration.quadratic_defect_subtractive hf hg v,
      second_derivative_algebra_and_integration.second_form_quadratic_scaling hf c v, second_derivative_algebra_and_integration.second_deriv_const_zero c y v, ?_⟩
    rw [second_derivative_algebra_and_integration.second_deriv_product_rule hf hg v, second_derivative_algebra_and_integration.complexified_derivative_inner_product]
  · intro n f g y v
    exact ⟨second_derivative_algebra_and_integration.second_deriv_bound f y v, fun h => second_derivative_algebra_and_integration.local_congruence_quadratic_defect_and_norm_estimates h v⟩
  · intro n g y u v hg
    exact second_derivative_algebra_and_integration.complex_second_deriv_symmetry hg u v
  · intro n O g θ v hO hg hθ
    exact second_derivative_algebra_and_integration.closure_and_parts weighted_summable_submodule hO hg hθ v
  · intro n k t φ y a b h
    exact second_derivative_algebra_and_integration.sum_linearity_second_derivative_algebra_and_integration k t φ y a b h
  · intro n τ τ' φ φ' y a b
    refine ⟨fun h1 h2 => second_derivative_algebra_and_integration.local_congruence_second_derivative_algebra_and_integration h1 h2 a b, fun hy => ?_⟩
    rw [second_derivative_algebra_and_integration.local_congruence_second_derivative_algebra_and_integration (notMem_tsupport_iff_eventuallyEq.mp hy)
      (Filter.EventuallyEq.refl _ φ) a b, second_derivative_algebra_and_integration.defect_zero_zero]

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
