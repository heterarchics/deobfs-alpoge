import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace bounded_height_framework.main_multivariable_approximation.complex_derivative_estimates

variable {n : ℕ}

private lemma contdiff_mul_smooth_cutoff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {u θ : complex_vector_main_multivariable_approximation n → 𝔸} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ Ω) : ContDiff ℝ ∞ fun y => u y * θ y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact (hu.contDiffAt (sym_implies.mem_nhds hy)).mul hθ.contDiffAt
  · have h0 : θ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hy (hs h))
    have : (fun y => u y * θ y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [h0] with z hz
      simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq this

private lemma local_congruence_quadratic_defect_and_norm_estimates {f g : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (h : f =ᶠ[𝓝 y] g) (v : complex_vector_main_multivariable_approximation n) :
    complex_hessian_quadratic_form_main_multivariable_approximation f y v = complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [h.fderiv.fderiv_eq]

private lemma local_agreement_complex_derivative {f g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (h : f =ᶠ[𝓝 y] g) (v : complex_vector_main_multivariable_approximation n) :
    complex_anti_holomorphic_derivative f y v = complex_anti_holomorphic_derivative g y v := by
  unfold complex_anti_holomorphic_derivative
  rw [h.fderiv_eq]

private lemma complex_derivative_congr {f g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (h : f =ᶠ[𝓝 y] g) (v : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative f y v = complex_holomorphic_derivative g y v := by
  unfold complex_holomorphic_derivative
  rw [h.fderiv_eq]

private def complex_derivative_of_real (u : complex_vector_main_multivariable_approximation n → ℝ) (y v : complex_vector_main_multivariable_approximation n) : ℂ :=
  ((fderiv ℝ u y v : ℂ) - I * (fderiv ℝ u y (I • v) : ℂ)) / 2

private lemma complex_derivative_eq_formula {u : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (hu : DifferentiableAt ℝ u y) (v : complex_vector_main_multivariable_approximation n) :
    complex_anti_holomorphic_derivative (fun z => (u z : ℂ)) y v = complex_derivative_of_real u y v := by
  have : fderiv ℝ (fun z => (u z : ℂ)) y = ofRealCLM.comp (fderiv ℝ u y) :=
    (ofRealCLM.hasFDerivAt.comp y hu.hasFDerivAt).fderiv
  simp [complex_anti_holomorphic_derivative, complex_derivative_of_real, this]

private lemma complex_derivative_product_rule_complex_derivative_estimates {f g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : complex_vector_main_multivariable_approximation n) :
    complex_anti_holomorphic_derivative (fun z => f z * g z) y v = complex_anti_holomorphic_derivative f y v * g y + f y * complex_anti_holomorphic_derivative g y v := by
  have : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y := fderiv_mul hf hg
  simp only [complex_anti_holomorphic_derivative, this, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma complex_derivative_exp_rule {u : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (hu : DifferentiableAt ℝ u y) (v : complex_vector_main_multivariable_approximation n) :
    complex_anti_holomorphic_derivative (fun z => (Real.exp (u z) : ℂ)) y v = Real.exp (u y) * complex_derivative_of_real u y v := by
  rw [complex_derivative_eq_formula (hu.exp) v]
  have : fderiv ℝ (fun z => Real.exp (u z)) y = Real.exp (u y) • fderiv ℝ u y := by
    simpa using (hu.hasFDerivAt.exp).fderiv
  simp only [complex_derivative_of_real, this, ContinuousLinearMap.smul_apply, smul_eq_mul, ofReal_mul]
  ring

private lemma complex_derivative_sub {u w : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (hu : DifferentiableAt ℝ u y)
    (hw : DifferentiableAt ℝ w y) (v : complex_vector_main_multivariable_approximation n) : complex_derivative_of_real (fun z => u z - w z) y v = complex_derivative_of_real u y v - complex_derivative_of_real w y v := by
  have : fderiv ℝ (fun z => u z - w z) y = fderiv ℝ u y - fderiv ℝ w y := fderiv_sub hu hw
  simp only [complex_derivative_of_real, this, ContinuousLinearMap.sub_apply, ofReal_sub]
  ring

private lemma memLp_of_l2_integral_finite {f : complex_vector_main_multivariable_approximation n → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) < ⊤) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hf]
  refine ⟨hf.norm.pow 2, ?_⟩
  have e : ∀ y, ‖‖f y‖ ^ 2‖ₑ = ENNReal.ofReal (‖f y‖ ^ 2) := fun y => Real.enorm_eq_ofReal (by positivity)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma integrable_of_nonneg_finite_integral {f : complex_vector_main_multivariable_approximation n → ℝ} (hf : AEStronglyMeasurable f volume)
    (h0 : ∀ y, 0 ≤ f y) (h : ∫⁻ y, ENNReal.ofReal (f y) < ⊤) : Integrable f := by
  refine ⟨hf, ?_⟩
  have e : ∀ y, ‖f y‖ₑ = ENNReal.ofReal (f y) := fun y => Real.enorm_eq_ofReal (h0 y)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma integrable_L2_times_compact_support {f g : complex_vector_main_multivariable_approximation n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (hgs : HasCompactSupport g) : Integrable fun y => f y * g y :=
  hf.integrable_mul (q := 2) (hg.memLp_of_hasCompactSupport hgs)

private lemma norm_le_norm_sq (v : complex_vector_main_multivariable_approximation n) : ‖v‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v := by
  have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) ^ 2 := by gcongr
    _ = squared_norm_sum_main_multivariable_approximation v := Real.sq_sqrt h0

private lemma second_fderiv_remainder_bound (f : complex_vector_main_multivariable_approximation n → ℝ) (y v : complex_vector_main_multivariable_approximation n) :
    |complex_hessian_quadratic_form_main_multivariable_approximation f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * squared_norm_sum_main_multivariable_approximation v / 2 := by
  have h1 : ‖fderiv ℝ (fderiv ℝ f) y v v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ :=
    (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 : ‖fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ := by
    have := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
    simpa [norm_smul] using this
  have h3 := norm_le_norm_sq v
  have h4 : 0 ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ := norm_nonneg _
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  rw [Real.norm_eq_abs] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

private lemma second_derivative_remainder_at_zero (f : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) : complex_hessian_quadratic_form_main_multivariable_approximation f y 0 = 0 := by
  simp [complex_hessian_quadratic_form_main_multivariable_approximation]

private lemma complex_derivative_continuous {u : complex_vector_main_multivariable_approximation n → ℝ} (hu : ContDiff ℝ ∞ u) (v : complex_vector_main_multivariable_approximation n) :
    Continuous fun y => complex_derivative_of_real u y v := by
  have h := hu.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ u y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ u y (I • v) := h.clm_apply continuous_const
  exact ((continuous_ofReal.comp h1).sub (continuous_const.mul (continuous_ofReal.comp h2))).div_const 2

private lemma complex_derivative_continuous_complex {θ : complex_vector_main_multivariable_approximation n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : complex_vector_main_multivariable_approximation n) :
    Continuous fun y => complex_anti_holomorphic_derivative θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ θ y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ θ y (I • v) := h.clm_apply continuous_const
  exact (h1.sub (continuous_const.mul h2)).div_const 2

private lemma complex_derivative_compact_support {θ : complex_vector_main_multivariable_approximation n → ℂ} (hθ : HasCompactSupport θ) (v : complex_vector_main_multivariable_approximation n) :
    HasCompactSupport fun y => complex_anti_holomorphic_derivative θ y v := by
  have h := hθ.fderiv (𝕜 := ℝ)
  exact h.comp_left (g := fun L : complex_vector_main_multivariable_approximation n →L[ℝ] ℂ => (L v - I * L (I • v)) / 2) (by simp)

private lemma second_derivative_remainder_continuous {u : complex_vector_main_multivariable_approximation n → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous fun p : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation n => complex_hessian_quadratic_form_main_multivariable_approximation u p.1 p.2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by exact WithTop.coe_le_coe.2 le_top)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ u)) := h1.continuous_fderiv (by simp)
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  have a : Continuous fun p : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation n => fderiv ℝ (fderiv ℝ u) p.1 p.2 p.2 :=
    ((h2.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have b : Continuous fun p : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation n => fderiv ℝ (fderiv ℝ u) p.1 (I • p.2) (I • p.2) :=
    ((h2.comp continuous_fst).clm_apply (continuous_snd.const_smul I)).clm_apply
      (continuous_snd.const_smul I)
  exact (a.add b).div_const 4

private lemma norm_continuity : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation n → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  fun_prop

private lemma finite_cauchy_schwarz_inequality (a b : complex_vector_main_multivariable_approximation n) : ‖∑ j, a j * b j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation a * squared_norm_sum_main_multivariable_approximation b := by
  have h1 : ‖∑ j, a j * b j‖ ≤ ∑ j, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by gcongr
    _ ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = squared_norm_sum_main_multivariable_approximation a * squared_norm_sum_main_multivariable_approximation b := rfl

theorem main_integral_estimate_complex_derivative_estimates (hW : bochner_inequality_with_compensation) {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω)
    {φ₀ φ ψ : complex_vector_main_multivariable_approximation n → ℝ} (h_cont_diff_8 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (h_main_hypothesis : ∀ y ∈ Ω, ∀ v, complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y v + 2 * squared_norm_sum_main_multivariable_approximation (fun j => complex_anti_holomorphic_derivative (fun z => (ψ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j)) * squared_norm_sum_main_multivariable_approximation v ≤
      complex_hessian_quadratic_form_main_multivariable_approximation φ y v)
    {C : Set (complex_vector_main_multivariable_approximation n)} (hC : IsCompact C) (map_zmultiples_eq : C ⊆ Ω)
    {χ : complex_vector_main_multivariable_approximation n → ℝ} (hχ : compact_support_test_function Ω fun z => (χ z : ℂ)) (h_cont_diff_3 : ∀ᶠ z in 𝓝ˢ C, χ z = 1)
    (α : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) (t : complex_vector_main_multivariable_approximation n → ℂ) (γ : Fin n → Fin n → complex_vector_main_multivariable_approximation n → ℂ)
    (hα : AEStronglyMeasurable α volume) (ht : AEStronglyMeasurable t volume)
    (hγ : ∀ j k, AEStronglyMeasurable (γ j k) volume)
    (alpha_zero_outside : ∀ y ∉ C, α y = 0) (h_trdeg_bound : ∀ y ∉ C, t y = 0) (gamma_vanishing : ∀ y ∉ C, ∀ j k, γ j k y = 0)
    (top_val_lt_top : ∫⁻ y, ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation (α y)) < ⊤) (h_intro_22 : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2) < ⊤)
    (h_gamma_in_lattice : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2) < ⊤)
    (hT : ∀ θ, compact_support_test_function Ω θ → ∫ y, (∑ j, α y j * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, compact_support_test_function Ω θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - α y j * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation k))) :
    ∫⁻ y, ENNReal.ofReal (complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
  classical
  obtain ⟨hχs, has_compact_support, h_chi_ne_zero⟩ := hχ
  have hsupp : Function.support (fun z => (χ z : ℂ)) = Function.support χ := by
    ext z; simp
  have h_last_cond : ContDiff ℝ ∞ χ := by
    have := (Complex.reCLM.contDiff (n := ∞)).comp hχs
    simpa [Function.comp_def] using this
  have tsupport_subset_omega : tsupport χ ⊆ Ω := by
    simpa [tsupport, hsupp] using h_chi_ne_zero
  set lifted_valuation_map : complex_vector_main_multivariable_approximation n → ℝ := fun y => φ y * χ y with hφt
  set lifting_valuation_ring_fn : complex_vector_main_multivariable_approximation n → ℝ := fun y => ψ y * χ y with h_tendsto
  have h_smooth_cutoff_diff : ContDiff ℝ ∞ lifted_valuation_map := contdiff_mul_smooth_cutoff sym_implies hφ h_last_cond tsupport_subset_omega
  have cont_diff : ContDiff ℝ ∞ lifting_valuation_ring_fn := contdiff_mul_smooth_cutoff sym_implies hψ h_last_cond tsupport_subset_omega
  have h_mapped_poly_degree : ∀ y, DifferentiableAt ℝ lifted_valuation_map y := fun y => (h_smooth_cutoff_diff.differentiable (by simp)).differentiableAt
  have hdψ : ∀ y, DifferentiableAt ℝ lifting_valuation_ring_fn y := fun y => (cont_diff.differentiable (by simp)).differentiableAt
  have hloc : ∀ y ∈ C, ∀ᶠ z in 𝓝 y, χ z = 1 := fun y hy => h_cont_diff_3.filter_mono (nhds_le_nhdsSet hy)
  have phi_decomposition : ∀ y ∈ C, lifted_valuation_map =ᶠ[𝓝 y] φ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [hφt, hz]
  have h_psi_alg_map : ∀ y ∈ C, lifting_valuation_ring_fn =ᶠ[𝓝 y] ψ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [h_tendsto, hz]
  have h_phi_eq_sum : ∀ y ∈ C, lifted_valuation_map y = φ y := fun y hy => (phi_decomposition y hy).eq_of_nhds
  have h_psi_eq_2 : ∀ y ∈ C, lifting_valuation_ring_fn y = ψ y := fun y hy => (h_psi_alg_map y hy).eq_of_nhds
  set d : Fin n → complex_vector_main_multivariable_approximation n → ℂ := fun j y => complex_derivative_of_real lifted_valuation_map y (standard_basis_vector_main_multivariable_approximation j) - complex_derivative_of_real lifting_valuation_ring_fn y (standard_basis_vector_main_multivariable_approximation j) with hd
  have hdc : ∀ j, Continuous (d j) := fun j =>
    (complex_derivative_continuous h_smooth_cutoff_diff (standard_basis_vector_main_multivariable_approximation j)).sub (complex_derivative_continuous cont_diff (standard_basis_vector_main_multivariable_approximation j))
  set β : complex_vector_main_multivariable_approximation n → ℂ := fun y => ∑ j, α y j * d j y - t y * (Real.exp (lifting_valuation_ring_fn y) : ℂ) with hβ
  have polynomial_eval_preserves_integral_bound : ∀ f : complex_vector_main_multivariable_approximation n → ℝ, Continuous f → ∃ M, ∀ y ∈ C, |f y| ≤ M := fun f hf => by
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun y hy => by simpa [Real.norm_eq_abs] using hM y hy⟩
  have h_mem_biunion : ∀ j, AEStronglyMeasurable (fun y => α y j) volume := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have sieve_exists : ∀ (v : complex_vector_main_multivariable_approximation n) j, ‖v j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v := fun v j =>
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  have h_sum_nonneg_3 : ∀ v : complex_vector_main_multivariable_approximation n, 0 ≤ squared_norm_sum_main_multivariable_approximation v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have house_bound : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    memLp_of_l2_integral_finite (h_mem_biunion j) (lt_of_le_of_lt
      (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (sieve_exists (α y) j)) top_val_lt_top)
  have hmt : MemLp t 2 := memLp_of_l2_integral_finite ht h_intro_22
  have gamma_mem_lp : ∀ j k, MemLp (γ j k) 2 := fun j k => memLp_of_l2_integral_finite (hγ j k) (h_gamma_in_lattice j k)
  have ideal_choice : Integrable fun y => squared_norm_sum_main_multivariable_approximation (α y) :=
    integrable_of_nonneg_finite_integral (norm_continuity.comp_aestronglyMeasurable hα) (fun y => h_sum_nonneg_3 _) top_val_lt_top
  have h_index_2 : Integrable fun y => ‖t y‖ ^ 2 :=
    integrable_of_nonneg_finite_integral (ht.norm.pow 2) (fun y => by positivity) h_intro_22
  have h_gamma_sq_integrable : ∀ j k, Integrable fun y => ‖γ j k y‖ ^ 2 := fun j k =>
    integrable_of_nonneg_finite_integral ((hγ j k).norm.pow 2) (fun y => by positivity) (h_gamma_in_lattice j k)
  obtain ⟨valuation_integral_closure_galois, h_det_eq_2⟩ := polynomial_eval_preserves_integral_bound (fun y => ∑ j, ‖d j y‖) (continuous_finsetSum _ fun j _ => (hdc j).norm)
  obtain ⟨linear_equiv_of_map, norm_sum_eq_m⟩ := polynomial_eval_preserves_integral_bound (fun y => Real.exp (lifting_valuation_ring_fn y)) (Real.continuous_exp.comp cont_diff.continuous)
  set M' : ℝ := max (max valuation_integral_closure_galois linear_equiv_of_map) 0 with hM'
  have h_bounded_height_2 : ∀ y, ‖β y‖ ≤ M' * (∑ j, ‖α y j‖ + ‖t y‖) := by
    intro y
    by_cases hy : y ∈ C
    · have h1 : ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (lifting_valuation_ring_fn y) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (le_of_eq (by simp))) ?_)
        simp [abs_of_pos (Real.exp_pos _)]
      have hd' : ∀ j, ‖d j y‖ ≤ M' := fun j => by
        have := h_det_eq_2 y hy
        have h2 : ‖d j y‖ ≤ ∑ i, ‖d i y‖ :=
          Finset.single_le_sum (f := fun i => ‖d i y‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
        have h3 : ∑ i, ‖d i y‖ ≤ |∑ i, ‖d i y‖| := le_abs_self _
        have : valuation_integral_closure_galois ≤ M' := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have coroot_commutes_with_other_e : Real.exp (lifting_valuation_ring_fn y) ≤ M' := by
        have := norm_sum_eq_m y hy
        rw [abs_of_pos (Real.exp_pos _)] at this
        exact this.trans (le_trans (le_max_right _ _) (le_max_left _ _))
      calc ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (lifting_valuation_ring_fn y) := h1
        _ ≤ ∑ j, ‖α y j‖ * M' + ‖t y‖ * M' := by
          gcongr with j
          exact hd' j
        _ = M' * (∑ j, ‖α y j‖ + ‖t y‖) := by rw [← Finset.sum_mul]; ring
    · have : β y = 0 := by simp [hβ, alpha_zero_outside y hy, h_trdeg_bound y hy]
      rw [this, norm_zero]
      have : 0 ≤ M' := le_max_right _ _
      positivity
  have h_beta_in_span : AEStronglyMeasurable β volume := by
    refine (Finset.aestronglyMeasurable_fun_sum (f := fun j y => α y j * d j y) _ fun j _ => ?_).sub ?_
    · exact (h_mem_biunion j).mul (hdc j).aestronglyMeasurable
    · exact ht.mul (continuous_ofReal.comp (Real.continuous_exp.comp cont_diff.continuous)).aestronglyMeasurable
  have h_free_lattice_eval : MemLp β 2 := by
    have hg : MemLp (fun y => M' * (∑ j, ‖α y j‖ + ‖t y‖)) 2 :=
      ((memLp_finsetSum _ fun j _ => (house_bound j).norm).add hmt.norm).const_mul M'
    refine hg.of_le h_beta_in_span (Eventually.of_forall fun y => (h_bounded_height_2 y).trans (le_of_eq ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg]
    have : 0 ≤ M' := le_max_right _ _
    positivity
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hout : ∀ y, R < ‖y‖ → y ∉ C := fun y hy h_c_exists => by
    have := hR h_c_exists
    rw [mem_closedBall_zero_iff] at this
    linarith
  have hE : ContDiff ℝ ∞ fun y => (Real.exp (lifted_valuation_map y - lifting_valuation_ring_fn y) : ℂ) := by
    have := ofRealCLM.contDiff.comp ((h_smooth_cutoff_diff.sub cont_diff).exp)
    simpa [Function.comp_def] using this
  have h_integration_by_parts : ∀ θ, compact_support_test_function univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) := by
    intro θ hθ
    obtain ⟨hθs, h_continuous_theta, -⟩ := hθ
    set ϑ : complex_vector_main_multivariable_approximation n → ℂ := fun y => (χ y : ℂ) * (θ y * (Real.exp (lifted_valuation_map y - lifting_valuation_ring_fn y) : ℂ)) with h_threshold_pos
    have h_test_function : compact_support_test_function Ω ϑ :=
      ⟨hχs.mul (hθs.mul hE), has_compact_support.mul_right, (tsupport_mul_subset_left).trans h_chi_ne_zero⟩
    have vanishing_ideal_properties : ∀ y, (∑ j, α y j * complex_anti_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∑ j, α y j * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) + θ y * ∑ j, α y j * d j y := by
      intro y
      by_cases hy : y ∈ C
      · have homogeneous_form_eval_diophantine_approximation_main_2 : ϑ =ᶠ[𝓝 y] fun z => θ z * (Real.exp (lifted_valuation_map z - lifting_valuation_ring_fn z) : ℂ) := by
          filter_upwards [hloc y hy] with z hz
          simp [h_threshold_pos, hz]
        have h_gaussian_diff : DifferentiableAt ℝ θ y := (hθs.differentiable (by simp)).differentiableAt
        have disc_formula : DifferentiableAt ℝ (fun z => (Real.exp (lifted_valuation_map z - lifting_valuation_ring_fn z) : ℂ)) y :=
          (hE.differentiable (by simp)).differentiableAt
        have h_deriv_formula : ∀ j, complex_anti_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation j) = complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) * (Real.exp (lifted_valuation_map y - lifting_valuation_ring_fn y) : ℂ) +
            θ y * ((Real.exp (lifted_valuation_map y - lifting_valuation_ring_fn y) : ℂ) * d j y) := by
          intro j
          rw [local_agreement_complex_derivative homogeneous_form_eval_diophantine_approximation_main_2, complex_derivative_product_rule_complex_derivative_estimates h_gaussian_diff disc_formula,
            complex_derivative_exp_rule (u := fun z => lifted_valuation_map z - lifting_valuation_ring_fn z) ((h_mapped_poly_degree y).sub (hdψ y)), complex_derivative_sub (h_mapped_poly_degree y) (hdψ y)]
        have sorted_enumeration_tail : (Real.exp (lifted_valuation_map y - lifting_valuation_ring_fn y) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = 1 := by
          rw [← ofReal_mul, ← Real.exp_add, h_phi_eq_sum y hy, h_psi_eq_2 y hy]
          simp
        simp only [h_deriv_formula, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        linear_combination (α y j * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) + θ y * (α y j * d j y)) * sorted_enumeration_tail
      · simp [alpha_zero_outside y hy]
    have lie_adjoint_and_bilinear_forms : ∀ y, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = t y * θ y * (Real.exp (lifting_valuation_ring_fn y) : ℂ) := by
      intro y
      by_cases hy : y ∈ C
      · have h1 : χ y = 1 := (hloc y hy).self_of_nhds
        have h2 : (Real.exp (lifted_valuation_map y - lifting_valuation_ring_fn y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
            (Real.exp (lifting_valuation_ring_fn y) : ℂ) := by
          rw [← ofReal_mul, ← Real.exp_add, h_phi_eq_sum y hy, h_psi_eq_2 y hy]
          congr 2
          ring
        simp only [h_threshold_pos, h1, ofReal_one, one_mul]
        linear_combination (t y * θ y) * h2
      · simp [h_trdeg_bound y hy]
    have key : ∫ y, (∑ j, α y j * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) + θ y * ∑ j, α y j * d j y) =
        ∫ y, t y * θ y * (Real.exp (lifting_valuation_ring_fn y) : ℂ) := by
      have := hT ϑ h_test_function
      rwa [integral_congr_ae (Eventually.of_forall vanishing_ideal_properties), integral_congr_ae (Eventually.of_forall lie_adjoint_and_bilinear_forms)] at this
    have full_sum_bounds_and_degree_inequality : Integrable fun y => ∑ j, α y j * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) :=
      integrable_finsetSum _ fun j _ =>
        integrable_L2_times_compact_support (house_bound j) (complex_derivative_continuous_complex hθs _) (complex_derivative_compact_support h_continuous_theta _)
    have doubled_fin : Integrable fun y => θ y * ∑ j, α y j * d j y := by
      have : (fun y => θ y * ∑ j, α y j * d j y) = fun y => ∑ j, α y j * (θ y * d j y) := by
        funext y
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact integrable_finsetSum _ fun j _ =>
        integrable_L2_times_compact_support (house_bound j) (hθs.continuous.mul (hdc j)) h_continuous_theta.mul_right
    have index_type_sum_torus_fourier_theta_series : Integrable fun y => t y * θ y * (Real.exp (lifting_valuation_ring_fn y) : ℂ) := by
      have : (fun y => t y * θ y * (Real.exp (lifting_valuation_ring_fn y) : ℂ)) =
          fun y => t y * (θ y * (Real.exp (lifting_valuation_ring_fn y) : ℂ)) := by
        funext y; ring
      rw [this]
      exact integrable_L2_times_compact_support hmt
        (hθs.continuous.mul (continuous_ofReal.comp (Real.continuous_exp.comp cont_diff.continuous)))
        h_continuous_theta.mul_right
    have h_product : (fun y => β y * θ y) =
        fun y => θ y * ∑ j, α y j * d j y - t y * θ y * (Real.exp (lifting_valuation_ring_fn y) : ℂ) := by
      funext y
      simp only [hβ]
      ring
    rw [h_product, integral_sub doubled_fin index_type_sum_torus_fourier_theta_series, ← key, integral_add full_sum_bounds_and_degree_inequality doubled_fin]
    ring
  have h_integral_eq : ∀ θ, compact_support_test_function univ θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - α y j * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation k)) := by
    intro θ hθ j k
    obtain ⟨hθs, h_continuous_theta, -⟩ := hθ
    set ϑ : complex_vector_main_multivariable_approximation n → ℂ := fun y => (χ y : ℂ) * θ y with h_threshold_pos
    have h_test_function : compact_support_test_function Ω ϑ := ⟨hχs.mul hθs, has_compact_support.mul_right, (tsupport_mul_subset_left).trans h_chi_ne_zero⟩
    have product_manifold_block_decomposition : ∀ y, γ j k y * ϑ y = γ j k y * θ y := by
      intro y
      by_cases hy : y ∈ C
      · simp [h_threshold_pos, (hloc y hy).self_of_nhds]
      · simp [gamma_vanishing y hy]
    have matrix_auxiliary_linear_relation_existence : ∀ y, α y k * complex_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation j) - α y j * complex_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation k) =
        α y k * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - α y j * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation k) := by
      intro y
      by_cases hy : y ∈ C
      · have homogeneous_form_eval_diophantine_approximation_main_2 : ϑ =ᶠ[𝓝 y] θ := by
          filter_upwards [hloc y hy] with z hz
          simp [h_threshold_pos, hz]
        rw [complex_derivative_congr homogeneous_form_eval_diophantine_approximation_main_2, complex_derivative_congr homogeneous_form_eval_diophantine_approximation_main_2]
      · simp [alpha_zero_outside y hy]
    have := hS ϑ h_test_function j k
    rwa [integral_congr_ae (Eventually.of_forall product_manifold_block_decomposition), integral_congr_ae (Eventually.of_forall matrix_auxiliary_linear_relation_existence)] at this
  have h_w_le_lift := hW n lifted_valuation_map (fun j y => α y j) β γ R h_smooth_cutoff_diff house_bound h_free_lattice_eval gamma_mem_lp
    (fun y hy => ⟨by simp [hβ, alpha_zero_outside y (hout y hy), h_trdeg_bound y (hout y hy)],
      fun j => ⟨by simp [alpha_zero_outside y (hout y hy)], fun k => gamma_vanishing y (hout y hy) j k⟩⟩)
    (fun θ hθ => ⟨h_integration_by_parts θ hθ, h_integral_eq θ hθ⟩)
  set e : complex_vector_main_multivariable_approximation n → ℝ := fun y => Real.exp (-lifted_valuation_map y) with he
  have valued_unique_under_divisibility : Continuous e := Real.continuous_exp.comp h_smooth_cutoff_diff.continuous.neg
  set pair_nb_condition : complex_vector_main_multivariable_approximation n → ℝ := fun y => 2 * squared_norm_sum_main_multivariable_approximation (fun j => complex_derivative_of_real lifting_valuation_ring_fn y (standard_basis_vector_main_multivariable_approximation j)) * e y with hFa
  have h_continuous_14 : Continuous pair_nb_condition :=
    (continuous_const.mul (norm_continuity.comp (continuous_pi fun j => complex_derivative_continuous cont_diff (standard_basis_vector_main_multivariable_approximation j)))).mul valued_unique_under_divisibility
  set size_bound_condition_good_triples_height : complex_vector_main_multivariable_approximation n → ℝ := fun y => Real.exp (-(lifted_valuation_map y - 2 * lifting_valuation_ring_fn y)) with chi_in_weighted_set
  have h_continuous_11 : Continuous size_bound_condition_good_triples_height :=
    Real.continuous_exp.comp ((h_smooth_cutoff_diff.continuous.sub (continuous_const.mul cont_diff.continuous)).neg)
  set S : complex_vector_main_multivariable_approximation n → ℝ := fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 with hS'
  have hS0 : ∀ y, 0 ≤ S y := fun y => by positivity
  have hIS : Integrable S :=
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => h_gamma_sq_integrable j k).div_const 2
  have h_integral_bound_3 : ∀ (F g : complex_vector_main_multivariable_approximation n → ℝ), Continuous F → Integrable g → (∀ y, 0 ≤ g y) →
      (∀ y ∉ C, g y = 0) → Integrable fun y => F y * g y := by
    intro F g hF hg hg0 g_plus_two_le_error
    obtain ⟨M, hM⟩ := polynomial_eval_preserves_integral_bound F hF
    refine Integrable.mono' (hg.const_mul M) (hF.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ C
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 y)]
      exact mul_le_mul_of_nonneg_right (hM y hy) (hg0 y)
    · simp [g_plus_two_le_error y hy]
  have h_approx_zero : ∀ y ∉ C, squared_norm_sum_main_multivariable_approximation (α y) = 0 := fun y hy => by simp [alpha_zero_outside y hy, squared_norm_sum_main_multivariable_approximation]
  have image_submonoid : Integrable fun y => pair_nb_condition y * squared_norm_sum_main_multivariable_approximation (α y) :=
    h_integral_bound_3 pair_nb_condition _ h_continuous_14 ideal_choice (fun y => h_sum_nonneg_3 _) h_approx_zero
  have integrable_height : Integrable fun y => size_bound_condition_good_triples_height y * ‖t y‖ ^ 2 :=
    h_integral_bound_3 size_bound_condition_good_triples_height _ h_continuous_11 h_index_2 (fun y => by positivity) (fun y hy => by simp [h_trdeg_bound y hy])
  have iterated_lift_data : Integrable fun y => e y * S y :=
    h_integral_bound_3 e S valued_unique_under_divisibility hIS hS0 (fun y hy => by simp [hS', gamma_vanishing y hy])
  have local_cont_diff_congruence_2 : Continuous (fderiv ℝ (fderiv ℝ lifted_valuation_map)) :=
    (h_smooth_cutoff_diff.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).continuous_fderiv
      (by simp)
  have h_integrable_approx : Integrable fun y => complex_hessian_quadratic_form_main_multivariable_approximation lifted_valuation_map y (α y) * e y := by
    have hb := h_integral_bound_3 (fun y => ‖fderiv ℝ (fderiv ℝ lifted_valuation_map) y‖ * e y / 2) _ ((local_cont_diff_congruence_2.norm.mul valued_unique_under_divisibility).div_const 2)
      ideal_choice (fun y => h_sum_nonneg_3 _) h_approx_zero
    refine Integrable.mono' hb (((second_derivative_remainder_continuous h_smooth_cutoff_diff).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hα)).mul valued_unique_under_divisibility.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := second_fderiv_remainder_bound lifted_valuation_map y (α y)
    have he0 : 0 < e y := Real.exp_pos _
    calc |complex_hessian_quadratic_form_main_multivariable_approximation lifted_valuation_map y (α y)| * e y ≤ ‖fderiv ℝ (fderiv ℝ lifted_valuation_map) y‖ * squared_norm_sum_main_multivariable_approximation (α y) / 2 * e y := by gcongr
      _ = ‖fderiv ℝ (fderiv ℝ lifted_valuation_map) y‖ * e y / 2 * squared_norm_sum_main_multivariable_approximation (α y) := by ring
  have product_manifold_block_decomposition : ∀ y, (‖β y - ∑ j, complex_anti_holomorphic_derivative (fun z => (lifted_valuation_map z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-lifted_valuation_map y) ≤
      pair_nb_condition y * squared_norm_sum_main_multivariable_approximation (α y) + 2 * (size_bound_condition_good_triples_height y * ‖t y‖ ^ 2) + e y * S y := by
    intro y
    by_cases hy : y ∈ C
    · have h_derivative_real : ∀ j, complex_anti_holomorphic_derivative (fun z => (lifted_valuation_map z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) = complex_derivative_of_real lifted_valuation_map y (standard_basis_vector_main_multivariable_approximation j) := fun j =>
        complex_derivative_eq_formula (h_mapped_poly_degree y) _
      set a : ℂ := ∑ j, α y j * complex_derivative_of_real lifting_valuation_ring_fn y (standard_basis_vector_main_multivariable_approximation j) with ha
      set b : ℂ := t y * (Real.exp (lifting_valuation_ring_fn y) : ℂ) with hb
      have hx : β y - ∑ j, complex_anti_holomorphic_derivative (fun z => (lifted_valuation_map z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α y j = -(a + b) := by
        have h1 : ∑ j, complex_derivative_of_real lifted_valuation_map y (standard_basis_vector_main_multivariable_approximation j) * α y j = ∑ j, α y j * complex_derivative_of_real lifted_valuation_map y (standard_basis_vector_main_multivariable_approximation j) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        simp only [hβ, hd, h_derivative_real, h1, ha, hb, mul_sub, Finset.sum_sub_distrib]
        ring
      have hna : ‖a‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (α y) * squared_norm_sum_main_multivariable_approximation (fun j => complex_derivative_of_real lifting_valuation_ring_fn y (standard_basis_vector_main_multivariable_approximation j)) :=
        finite_cauchy_schwarz_inequality (α y) (fun j => complex_derivative_of_real lifting_valuation_ring_fn y (standard_basis_vector_main_multivariable_approximation j))
      have hnb : ‖b‖ = ‖t y‖ * Real.exp (lifting_valuation_ring_fn y) := by
        rw [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hab : ‖-(a + b)‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        rw [norm_neg]
        have := norm_add_le a b
        have h0 : 0 ≤ ‖a + b‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
      have gauge_approx_mono : size_bound_condition_good_triples_height y = Real.exp (lifting_valuation_ring_fn y) ^ 2 * e y := by
        simp only [chi_in_weighted_set, he, sq, ← Real.exp_add]
        congr 1
        ring
      have he0 : 0 ≤ e y := (Real.exp_pos _).le
      rw [hx, gauge_approx_mono]
      have key : ‖-(a + b)‖ ^ 2 ≤ 2 * (squared_norm_sum_main_multivariable_approximation (α y) * squared_norm_sum_main_multivariable_approximation (fun j => complex_derivative_of_real lifting_valuation_ring_fn y (standard_basis_vector_main_multivariable_approximation j))) +
          2 * (‖t y‖ ^ 2 * Real.exp (lifting_valuation_ring_fn y) ^ 2) := by
        have : ‖b‖ ^ 2 = ‖t y‖ ^ 2 * Real.exp (lifting_valuation_ring_fn y) ^ 2 := by rw [hnb]; ring
        linarith
      have : (‖-(a + b)‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-lifted_valuation_map y) =
          ‖-(a + b)‖ ^ 2 * e y + e y * S y := by
        simp only [he, hS']
        ring
      rw [this]
      have := mul_le_mul_of_nonneg_right key he0
      simp only [hFa]
      nlinarith
    · have beta_ne_zero : β y = 0 := by simp [hβ, alpha_zero_outside y hy, h_trdeg_bound y hy]
      simp [beta_ne_zero, alpha_zero_outside y hy, h_trdeg_bound y hy, squared_norm_sum_main_multivariable_approximation, hS', he, gamma_vanishing y hy]
  have matrix_auxiliary_linear_relation_existence : ∀ y, complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α y) * Real.exp (-φ y) + pair_nb_condition y * squared_norm_sum_main_multivariable_approximation (α y) ≤ complex_hessian_quadratic_form_main_multivariable_approximation lifted_valuation_map y (α y) * e y ∧
      0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α y) * Real.exp (-φ y) := by
    intro y
    by_cases hy : y ∈ C
    · have hl : complex_hessian_quadratic_form_main_multivariable_approximation lifted_valuation_map y (α y) = complex_hessian_quadratic_form_main_multivariable_approximation φ y (α y) := local_congruence_quadratic_defect_and_norm_estimates (phi_decomposition y hy) _
      have hr : (fun j => complex_derivative_of_real lifting_valuation_ring_fn y (standard_basis_vector_main_multivariable_approximation j)) = fun j => complex_anti_holomorphic_derivative (fun z => (ψ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) := by
        funext j
        rw [← complex_derivative_eq_formula (hdψ y)]
        exact local_agreement_complex_derivative (by filter_upwards [h_psi_alg_map y hy] with z hz; simp [hz]) _
      have h1 := h_main_hypothesis y (map_zmultiples_eq hy) (α y)
      have hE : 0 < Real.exp (-φ y) := Real.exp_pos _
      refine ⟨?_, mul_nonneg (hφ₀ y (map_zmultiples_eq hy) _) hE.le⟩
      simp only [hFa, he, hl, h_phi_eq_sum y hy, hr]
      nlinarith [mul_le_mul_of_nonneg_right h1 hE.le]
    · rw [alpha_zero_outside y hy]
      simp [second_derivative_remainder_at_zero, squared_norm_sum_main_multivariable_approximation]
  have hW' : ∫ y, complex_hessian_quadratic_form_main_multivariable_approximation lifted_valuation_map y (α y) * e y ≤ ∫ y, (‖β y - ∑ j, complex_anti_holomorphic_derivative (fun z => (lifted_valuation_map z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-lifted_valuation_map y) := h_w_le_lift
  have IR : Integrable fun y => pair_nb_condition y * squared_norm_sum_main_multivariable_approximation (α y) + 2 * (size_bound_condition_good_triples_height y * ‖t y‖ ^ 2) + e y * S y :=
    (image_submonoid.add (integrable_height.const_mul 2)).add iterated_lift_data
  have h2 : ∫ y, (‖β y - ∑ j, complex_anti_holomorphic_derivative (fun z => (lifted_valuation_map z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-lifted_valuation_map y) ≤
      ∫ y, (pair_nb_condition y * squared_norm_sum_main_multivariable_approximation (α y) + 2 * (size_bound_condition_good_triples_height y * ‖t y‖ ^ 2) + e y * S y) :=
    integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity) IR (Eventually.of_forall product_manifold_block_decomposition)
  have h3 : ∫ y, (complex_hessian_quadratic_form_main_multivariable_approximation lifted_valuation_map y (α y) * e y - pair_nb_condition y * squared_norm_sum_main_multivariable_approximation (α y)) ≤
      2 * (∫ y, size_bound_condition_good_triples_height y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
    rw [integral_sub h_integrable_approx image_submonoid]
    have h_integrable_4 : Integrable fun y => pair_nb_condition y * squared_norm_sum_main_multivariable_approximation (α y) + 2 * (size_bound_condition_good_triples_height y * ‖t y‖ ^ 2) := image_submonoid.add (integrable_height.const_mul 2)
    have integrable_height_times_norm : Integrable fun y => 2 * (size_bound_condition_good_triples_height y * ‖t y‖ ^ 2) := integrable_height.const_mul 2
    have aeval_valuation_one_preserved : ∫ y, (pair_nb_condition y * squared_norm_sum_main_multivariable_approximation (α y) + 2 * (size_bound_condition_good_triples_height y * ‖t y‖ ^ 2) + e y * S y) =
        (∫ y, pair_nb_condition y * squared_norm_sum_main_multivariable_approximation (α y)) + 2 * (∫ y, size_bound_condition_good_triples_height y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
      rw [integral_add h_integrable_4 iterated_lift_data, integral_add image_submonoid integrable_height_times_norm, integral_const_mul]
    have := hW'.trans (h2.trans aeval_valuation_one_preserved.le)
    linarith
  have struct_factor_bound_def : ∀ y, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation lifted_valuation_map y (α y) * e y - pair_nb_condition y * squared_norm_sum_main_multivariable_approximation (α y) := fun y => by
    linarith [(matrix_auxiliary_linear_relation_existence y).1, (matrix_auxiliary_linear_relation_existence y).2]
  have h_t_filter_eq : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) =
      ENNReal.ofReal (∫ y, size_bound_condition_good_triples_height y * ‖t y‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal integrable_height (Eventually.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ C
    · simp only [chi_in_weighted_set, h_phi_eq_sum y hy, h_psi_eq_2 y hy]
      ring_nf
    · simp [h_trdeg_bound y hy]
  have h_deriv_eq : (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 =
      ENNReal.ofReal (∫ y, e y * S y) := by
    rw [ofReal_integral_eq_lintegral_ofReal iterated_lift_data (Eventually.of_forall fun y => by positivity)]
    have hm : ∀ j k, AEMeasurable (fun y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) volume := fun j k =>
      (((hγ j k).norm.pow 2).mul valued_unique_under_divisibility.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    have hc : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y) := fun j k => lintegral_congr fun y => by
      by_cases hy : y ∈ C
      · simp only [he, h_phi_eq_sum y hy]
      · simp [gamma_vanishing y hy j k]
    simp_rw [hc]
    have existence_special_eigenvector : ∀ y, ENNReal.ofReal (e y * S y) =
        (∑ j, ∑ k, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) * 2⁻¹ := by
      intro y
      have h' : (∑ j, ∑ k, ‖γ j k y‖ ^ 2 * e y) = (∑ j, ∑ k, ‖γ j k y‖ ^ 2) * e y := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      have : e y * S y = (∑ j, ∑ k, ‖γ j k y‖ ^ 2 * e y) / 2 := by
        rw [h']
        simp only [hS']
        ring
      rw [this, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_sum_of_nonneg
        (fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
        ENNReal.ofReal_ofNat, div_eq_mul_inv]
      congr 1
      exact Finset.sum_congr rfl fun j _ =>
        ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [lintegral_congr existence_special_eigenvector, lintegral_mul_const' _ _ (by simp), div_eq_mul_inv,
      lintegral_finsetSum' (f := fun j y => ∑ k, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _
        fun j _ => Finset.aemeasurable_fun_sum _ fun k _ => hm j k]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (lintegral_finsetSum' (f := fun k y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _ fun k _ => hm j k).symm
  have nilpotent_approx_bound : 0 ≤ ∫ y, size_bound_condition_good_triples_height y * ‖t y‖ ^ 2 := integral_nonneg fun y => by positivity
  have h_gap_strict : 0 ≤ ∫ y, e y * S y := integral_nonneg fun y => by positivity
  calc ∫⁻ y, ENNReal.ofReal (complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α y) * Real.exp (-φ y))
      ≤ ∫⁻ y, ENNReal.ofReal (complex_hessian_quadratic_form_main_multivariable_approximation lifted_valuation_map y (α y) * e y - pair_nb_condition y * squared_norm_sum_main_multivariable_approximation (α y)) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (by linarith [(matrix_auxiliary_linear_relation_existence y).1])
    _ = ENNReal.ofReal (∫ y, (complex_hessian_quadratic_form_main_multivariable_approximation lifted_valuation_map y (α y) * e y - pair_nb_condition y * squared_norm_sum_main_multivariable_approximation (α y))) :=
        (ofReal_integral_eq_lintegral_ofReal (h_integrable_approx.sub image_submonoid) (Eventually.of_forall struct_factor_bound_def)).symm
    _ ≤ ENNReal.ofReal (2 * (∫ y, size_bound_condition_good_triples_height y * ‖t y‖ ^ 2) + ∫ y, e y * S y) := ENNReal.ofReal_le_ofReal h3
    _ = 2 * ENNReal.ofReal (∫ y, size_bound_condition_good_triples_height y * ‖t y‖ ^ 2) + ENNReal.ofReal (∫ y, e y * S y) := by
        rw [ENNReal.ofReal_add (by positivity) h_gap_strict, ENNReal.ofReal_mul (by norm_num)]
        simp
    _ = _ := by rw [h_t_filter_eq, h_deriv_eq]

end bounded_height_framework.main_multivariable_approximation.complex_derivative_estimates
