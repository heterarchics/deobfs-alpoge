import Proofs.test_function_integration
import Proofs.caccioppoli_cutoff_bound

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace bounded_height_framework.main_multivariable_approximation.lp_compact_support_bilinear

open test_function_integration_by_parts caccioppoli_inequality

variable {n : ℕ}

private lemma continuous_extension_by_zero {E : Type*} [NormedAddCommGroup E] {Ω K : Set (complex_vector_main_multivariable_approximation n)}
    {f : complex_vector_main_multivariable_approximation n → E} (sym_implies : IsOpen Ω) (hK : IsCompact K) (tsupport_subset_x : K ⊆ Ω) (hf : ContinuousOn f Ω)
    (h0 : ∀ y ∉ K, f y = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hf.continuousAt (sym_implies.mem_nhds hy)
  · have y_hyp : y ∉ K := fun h => hy (tsupport_subset_x h)
    have : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds y_hyp] with z hz using h0 z hz
    exact continuousAt_const.congr this.symm

private lemma memLp_compactly_supported_continuous {E : Type*} [NormedAddCommGroup E] {Ω K : Set (complex_vector_main_multivariable_approximation n)}
    {f : complex_vector_main_multivariable_approximation n → E} (p : ENNReal) (sym_implies : IsOpen Ω) (hK : IsCompact K) (tsupport_subset_x : K ⊆ Ω)
    (hf : ContinuousOn f Ω) (h0 : ∀ y ∉ K, f y = 0) : MemLp f p volume :=
  (continuous_extension_by_zero sym_implies hK tsupport_subset_x hf h0).memLp_of_hasCompactSupport (HasCompactSupport.intro hK h0)

private lemma continuousOn_lp_compact_support_bilinear_2 {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {g : complex_vector_main_multivariable_approximation n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : complex_vector_main_multivariable_approximation n) : ContinuousOn (fun y => complex_holomorphic_derivative g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen sym_implies (by simp)
  unfold complex_holomorphic_derivative
  fun_prop

private lemma continuousOn_lp_compact_support_bilinear_3 {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {g : complex_vector_main_multivariable_approximation n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : complex_vector_main_multivariable_approximation n) : ContinuousOn (fun y => complex_anti_holomorphic_derivative g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen sym_implies (by simp)
  unfold complex_anti_holomorphic_derivative
  fun_prop


private lemma second_directional_derivative_zero_outside_support {θ : complex_vector_main_multivariable_approximation n → ℂ} (y : complex_vector_main_multivariable_approximation n) (hy : y ∉ tsupport θ) (v : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [complex_holomorphic_derivative, this]

private lemma directional_derivative_zero_outside_support {θ : complex_vector_main_multivariable_approximation n → ℂ} (y : complex_vector_main_multivariable_approximation n) (hy : y ∉ tsupport θ) (v : complex_vector_main_multivariable_approximation n) :
    complex_anti_holomorphic_derivative θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [complex_anti_holomorphic_derivative, this]

private lemma exp_half_norm_squared_identity (x : ℝ) (z : ℂ) :
    ‖(Real.exp (x / 2) : ℂ) * z‖ ^ 2 = Real.exp x * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

private lemma exp_half_times_exp_neg_half (x : ℝ) :
    (Real.exp (x / 2) : ℂ) * (Real.exp (-x / 2) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero,
    Complex.ofReal_one]

private lemma exp_neg_half_mul_exp_half (x : ℝ) :
    (Real.exp (-x / 2) : ℂ) * (Real.exp (x / 2) : ℂ) = 1 := by
  rw [mul_comm, exp_half_times_exp_neg_half]

private lemma memLp_of_l2_integral_finite {μ : Measure (complex_vector_main_multivariable_approximation n)} {f : complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n)}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂μ < ⊤) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf).2
    ⟨hf.norm.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).2 h⟩

private lemma lp_integral_sq_lt_top {μ : Measure (complex_vector_main_multivariable_approximation n)} (X : Lp (EuclideanSpace ℂ (Fin n)) 2 μ) :
    ∫⁻ y, ENNReal.ofReal (‖(X : complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n)) y‖ ^ 2) ∂μ < ⊤ := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable X)).1 (Lp.memLp X)
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).1 h.2

private lemma sesqform_add_right (g : complex_vector_main_multivariable_approximation n → ℂ) (y u v : complex_vector_main_multivariable_approximation n) : complex_holomorphic_derivative g y (u + v) = complex_holomorphic_derivative g y u + complex_holomorphic_derivative g y v := by
  simp only [complex_holomorphic_derivative, smul_add, map_add]
  ring

private lemma bilinear_smul_conj (g : complex_vector_main_multivariable_approximation n → ℂ) (y : complex_vector_main_multivariable_approximation n) (c : ℂ) (v : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative g y (c • v) = conj c * complex_holomorphic_derivative g y v := by
  have key : ∀ w : complex_vector_main_multivariable_approximation n, c • w = c.re • w + c.im • (I • w) := by
    intro w
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hI : I • (c • v) = c.re • (I • v) - c.im • v := by
    rw [smul_comm, key (I • v), smul_smul, I_mul_I, neg_one_smul]
    simp only [smul_neg]
    abel
  simp only [complex_holomorphic_derivative]
  rw [hI, key v]
  simp only [map_add, map_sub, map_smul, Complex.real_smul]
  rw [show conj c = (c.re : ℂ) - c.im * I from by apply Complex.ext <;> simp]
  ring_nf
  rw [I_sq]
  ring

private lemma bilinear_zero (g : complex_vector_main_multivariable_approximation n → ℂ) (y : complex_vector_main_multivariable_approximation n) : complex_holomorphic_derivative g y 0 = 0 := by
  simp [complex_holomorphic_derivative]

private lemma sesqform_expand_finsupp (g : complex_vector_main_multivariable_approximation n → ℂ) (y v : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative g y v = ∑ i, conj (v i) * complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation i) := by
  have boolean_component_weight : v = ∑ i, v i • standard_basis_vector_main_multivariable_approximation i := by
    ext j
    simp [standard_basis_vector_main_multivariable_approximation, Pi.single_apply, Finset.sum_apply]
  have hsum : ∀ s : Finset (Fin n), complex_holomorphic_derivative g y (∑ i ∈ s, v i • standard_basis_vector_main_multivariable_approximation i) = ∑ i ∈ s, conj (v i) * complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [bilinear_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sesqform_add_right, bilinear_smul_conj, ih]
  conv_lhs => rw [boolean_component_weight]
  exact hsum _

set_option maxHeartbeats 800000 in
theorem main_integral_inequality_lp_compact_support_bilinear (hW : bochner_inequality_with_compensation) {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω)
    {g : complex_vector_main_multivariable_approximation n → ℂ} {F φ₀ φ ψ : complex_vector_main_multivariable_approximation n → ℝ} (hD : valuation_bound_def Ω g F φ₀) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (h_main_hypothesis : ∀ y ∈ Ω, ∀ v, complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y v + 2 * squared_norm_sum_main_multivariable_approximation (fun j => complex_anti_holomorphic_derivative (fun z => (ψ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j)) * squared_norm_sum_main_multivariable_approximation v ≤
      complex_hessian_quadratic_form_main_multivariable_approximation φ y v)
    (η : ℕ → complex_vector_main_multivariable_approximation n → ℝ) (b : ℝ) (hη : ∀ k, compact_support_test_function Ω fun z => (η k z : ℂ))
    (eta_bound_3 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (h_eta_eq : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (hf : top_val Ω (fun y => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j)) (φ - ψ) < ⊤)
    (hM : top_val Ω F (φ - 2 • ψ) < ⊤) (θ : Fin n → complex_vector_main_multivariable_approximation n → ℂ) (hθ : ∀ j, compact_support_test_function Ω (θ j)) :
    ‖∑ j, ∫ y, complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * θ j y‖ ^ 2 ≤ 2 * (top_val Ω F (φ - 2 • ψ)).toReal *
      ∫ y in Ω, ‖∑ j, complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
  classical
  have h_measurable_set : MeasurableSet Ω := sym_implies.measurableSet
  obtain ⟨hgs, h_cont_diff_8, hFc, h_finite_dim⟩ := hD
  set w₂ : complex_vector_main_multivariable_approximation n → ℝ := fun y => φ y - ψ y with def_w2
  have hw₂ : ContinuousOn w₂ Ω := hφ.continuousOn.sub hψ.continuousOn
  set K : Set (complex_vector_main_multivariable_approximation n) := ⋃ j, tsupport (θ j) with h_k_def_2
  have hK : IsCompact K := isCompact_iUnion fun j => (hθ j).2.1
  have tsupport_subset_x : K ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  let vec : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n) := WithLp.toLp 2
  set integrated_slice_measure : complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation i) with holomorphic_deriv_bound
  have h_continuous_on_4 : ContinuousOn integrated_slice_measure Ω := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    exact (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul (continuousOn_lp_compact_support_bilinear_2 sym_implies hgs _)
  have hfv : MemLp integrated_slice_measure 2 (volume.restrict Ω) := by
    refine memLp_of_l2_integral_finite (h_continuous_on_4.aestronglyMeasurable h_measurable_set) ?_
    refine lt_of_eq_of_lt (setLIntegral_congr_fun h_measurable_set fun y _ => ?_) hf
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold squared_norm_sum_main_multivariable_approximation
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [holomorphic_deriv_bound, vec, PiLp.toLp_apply, Pi.sub_apply]
    rw [exp_half_norm_squared_identity, mul_comm]
  set equivariant_function_weight : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hfv.toLp integrated_slice_measure with equiv_weight_def
  set volume_bound_measure : complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => -((Real.exp (w₂ y / 2) : ℂ) * conj (θ i y)) with h_vec_def_2
  have hav : MemLp volume_bound_measure 2 (volume.restrict Ω) := by
    refine (memLp_compactly_supported_continuous 2 sym_implies hK tsupport_subset_x ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact ((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul
        (Complex.continuous_conj.comp (hθ i).1.continuous).continuousOn).neg
    · intro y hy
      have : ∀ i, θ i y = 0 := fun i => image_eq_zero_of_notMem_tsupport
        (fun h => hy (mem_iUnion.2 ⟨i, h⟩))
      ext i
      simp [h_vec_def_2, vec, this]
  set A : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hav.toLp volume_bound_measure with ha_def_2
  set monomial_weight : {ϑ : complex_vector_main_multivariable_approximation n → ℂ // compact_support_test_function Ω ϑ} × Fin n × Fin n → complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n) :=
    fun p y => vec fun i => (Real.exp (w₂ y / 2) : ℂ) *
      ((if i = p.2.2 then conj (complex_holomorphic_derivative p.1.1 y (standard_basis_vector_main_multivariable_approximation p.2.1)) else 0) -
        (if i = p.2.1 then conj (complex_holomorphic_derivative p.1.1 y (standard_basis_vector_main_multivariable_approximation p.2.2)) else 0)) with h_conj_term
  have h_forall_k_j : ∀ p, MemLp (monomial_weight p) 2 (volume.restrict Ω) := by
    intro p
    refine (memLp_compactly_supported_continuous 2 sym_implies p.1.2.2.1 p.1.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      have h1 := (continuousOn_lp_compact_support_bilinear_2 isOpen_univ p.1.2.1.contDiffOn (standard_basis_vector_main_multivariable_approximation p.2.1)).mono (subset_univ Ω)
      have h2 := (continuousOn_lp_compact_support_bilinear_2 isOpen_univ p.1.2.1.contDiffOn (standard_basis_vector_main_multivariable_approximation p.2.2)).mono (subset_univ Ω)
      refine (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul ?_
      split_ifs
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub continuousOn_const
      · exact continuousOn_const.sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact continuousOn_const.sub continuousOn_const
    · intro y hy
      ext i
      simp [h_conj_term, vec, second_directional_derivative_zero_outside_support y hy]
  set D : {ϑ : complex_vector_main_multivariable_approximation n → ℂ // compact_support_test_function Ω ϑ} × Fin n × Fin n → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun p => (h_forall_k_j p).toLp (monomial_weight p) with hd_def
  set Z : Submodule ℂ (Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω)) :=
    (Submodule.span ℂ (Set.range D))ᗮ with z_def_3
  have h_orthogonal_implies : ∀ X, (∀ p, ⟪D p, X⟫_ℂ = 0) → X ∈ Z := by
    intro X hX
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; exact hX p
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have h_inner_product_integral : ∀ p X, ⟪D p, X⟫_ℂ = ∫ y in Ω, (Real.exp (w₂ y / 2) : ℂ) *
      (complex_holomorphic_derivative p.1.1 y (standard_basis_vector_main_multivariable_approximation p.2.1) * (X : complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n)) y p.2.2 -
        complex_holomorphic_derivative p.1.1 y (standard_basis_vector_main_multivariable_approximation p.2.2) * (X : complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n)) y p.2.1) := by
    intro p X
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(h_forall_k_j p).coeFn_toLp] with y hy
    simp only [hd_def]
    rw [hy, PiLp.inner_apply]
    simp only [h_conj_term, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, map_sub, Complex.conj_ofReal,
      apply_ite (starRingEnd ℂ), map_zero, Complex.conj_conj]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  set bv : {ϑ : complex_vector_main_multivariable_approximation n → ℂ // compact_support_test_function Ω ϑ} → complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n) :=
    fun ϑ y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * conj (complex_anti_holomorphic_derivative ϑ.1 y (standard_basis_vector_main_multivariable_approximation i)) with h_vec_def
  have hbv : ∀ ϑ, MemLp (bv ϑ) 2 (volume.restrict Ω) := by
    intro ϑ
    refine (memLp_compactly_supported_continuous 2 sym_implies ϑ.2.2.1 ϑ.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul
        (Complex.continuous_conj.comp_continuousOn
          ((continuousOn_lp_compact_support_bilinear_3 isOpen_univ ϑ.2.1.contDiffOn _).mono (subset_univ Ω)))
    · intro y hy
      ext i
      simp [h_vec_def, vec, directional_derivative_zero_outside_support y hy]
  set B : {ϑ : complex_vector_main_multivariable_approximation n → ℂ // compact_support_test_function Ω ϑ} → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun ϑ => (hbv ϑ).toLp (bv ϑ) with b_def
  have h_in_integers : equivariant_function_weight ∈ Z := by
    refine h_orthogonal_implies equivariant_function_weight fun p => ?_
    rw [h_inner_product_integral]
    have h_threshold_pos := p.1.2
    calc _ = ∫ y in Ω, (complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation p.2.2) * complex_holomorphic_derivative p.1.1 y (standard_basis_vector_main_multivariable_approximation p.2.1) -
          complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation p.2.1) * complex_holomorphic_derivative p.1.1 y (standard_basis_vector_main_multivariable_approximation p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [hfv.coeFn_toLp] with y hy
          simp only [equiv_weight_def]
          rw [hy]
          simp only [holomorphic_deriv_bound, vec, PiLp.toLp_apply]
          linear_combination (complex_holomorphic_derivative p.1.1 y (standard_basis_vector_main_multivariable_approximation p.2.1) * complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation p.2.2) -
            complex_holomorphic_derivative p.1.1 y (standard_basis_vector_main_multivariable_approximation p.2.2) * complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation p.2.1)) * exp_half_times_exp_neg_half (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact antisymmetric_integral_partial_derivatives sym_implies hgs h_threshold_pos _ _
          · intro y hy
            rw [second_directional_derivative_zero_outside_support y (fun h => hy (h_threshold_pos.2.2 h)), second_directional_derivative_zero_outside_support y (fun h => hy (h_threshold_pos.2.2 h))]
            ring
  have hc : ∀ (ϑ : {ϑ : complex_vector_main_multivariable_approximation n → ℂ // compact_support_test_function Ω ϑ}) y v,
      conj (complex_anti_holomorphic_derivative ϑ.1 y v) = complex_holomorphic_derivative (fun z => conj (ϑ.1 z)) y v := by
    intro ϑ y v
    have := fderiv_conj_eq_conj_fderiv (θ := fun z => conj (ϑ.1 z)) (y := y)
      ((conj_test_function ϑ.2).1.differentiable (by simp) y) v
    simp only [Complex.conj_conj] at this
    rw [this, Complex.conj_conj]
  have h_omega_bound : ∀ ϑ, B ϑ ∈ Z := by
    intro ϑ
    refine h_orthogonal_implies (B ϑ) fun p => ?_
    rw [h_inner_product_integral]
    calc _ = ∫ y in Ω, (complex_holomorphic_derivative (fun z => conj (ϑ.1 z)) y (standard_basis_vector_main_multivariable_approximation p.2.2) * complex_holomorphic_derivative p.1.1 y (standard_basis_vector_main_multivariable_approximation p.2.1) -
          complex_holomorphic_derivative (fun z => conj (ϑ.1 z)) y (standard_basis_vector_main_multivariable_approximation p.2.1) * complex_holomorphic_derivative p.1.1 y (standard_basis_vector_main_multivariable_approximation p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [(hbv ϑ).coeFn_toLp] with y hy
          simp only [b_def]
          rw [hy]
          simp only [h_vec_def, vec, PiLp.toLp_apply]
          rw [← hc, ← hc]
          linear_combination (complex_holomorphic_derivative p.1.1 y (standard_basis_vector_main_multivariable_approximation p.2.1) * conj (complex_anti_holomorphic_derivative ϑ.1 y (standard_basis_vector_main_multivariable_approximation p.2.2)) -
            complex_holomorphic_derivative p.1.1 y (standard_basis_vector_main_multivariable_approximation p.2.2) * conj (complex_anti_holomorphic_derivative ϑ.1 y (standard_basis_vector_main_multivariable_approximation p.2.1))) * exp_half_times_exp_neg_half (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact antisymmetric_integral_partial_derivatives sym_implies (conj_test_function ϑ.2).1.contDiffOn p.1.2 _ _
          · intro y hy
            rw [second_directional_derivative_zero_outside_support y (fun h => hy (p.1.2.2.2 h)), second_directional_derivative_zero_outside_support y (fun h => hy (p.1.2.2.2 h))]
            ring
  set A' := Z.starProjection A with def_a_prime
  have a_star_proj_mem : A' ∈ Z := Z.starProjection_apply_mem A
  have h_vanishing_ext : A - A' ∈ Zᗮ := Z.sub_starProjection_mem_orthogonal A
  have hA1 : ⟪equivariant_function_weight, A⟫_ℂ = ⟪equivariant_function_weight, A'⟫_ℂ := by
    have := Z.inner_right_of_mem_orthogonal h_in_integers h_vanishing_ext
    rwa [inner_sub_right, sub_eq_zero] at this
  have hA2 : ∀ ϑ, ⟪B ϑ, A⟫_ℂ = ⟪B ϑ, A'⟫_ℂ := fun ϑ => by
    have := Z.inner_right_of_mem_orthogonal (h_omega_bound ϑ) h_vanishing_ext
    rwa [inner_sub_right, sub_eq_zero] at this
  set α' : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n :=
    fun y i => (Real.exp (w₂ y / 2) : ℂ) * (A' : complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n)) y i with h_alpha_prime_def
  set t : complex_vector_main_multivariable_approximation n → ℂ := fun y => (Real.exp (φ y - 2 * ψ y) : ℂ) * ∑ j, conj (complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j))
    with t_def
  have hα : AEStronglyMeasurable α' (volume.restrict Ω) := by
    have h1 : AEStronglyMeasurable (fun y => (Real.exp (w₂ y / 2) : ℂ)) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).aestronglyMeasurable h_measurable_set
    have h2 : AEStronglyMeasurable (fun y => WithLp.ofLp ((A' : complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n)) y))
        (volume.restrict Ω) :=
      (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable A')
    exact h1.smul h2
  have top_val_lt_top : top_val Ω (fun y => squared_norm_sum_main_multivariable_approximation (α' y)) (φ - ψ) < ⊤ := by
    refine lt_of_eq_of_lt (setLIntegral_congr_fun h_measurable_set fun y _ => ?_) (lp_integral_sq_lt_top A')
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold squared_norm_sum_main_multivariable_approximation
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h_alpha_prime_def, Pi.sub_apply]
    rw [exp_half_norm_squared_identity, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    simp [def_w2]
  have h_log_bound_12 : ∀ j, ContinuousOn (fun y => complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j)) Ω := fun j =>
    (continuousOn_lp_compact_support_bilinear_2 isOpen_univ (hθ j).1.contDiffOn _).mono (subset_univ _)
  have hφ₁ : ContinuousOn (fun y => φ y - 2 * ψ y) Ω :=
    hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)
  have ht : AEStronglyMeasurable t (volume.restrict Ω) := by
    refine ContinuousOn.aestronglyMeasurable ?_ h_measurable_set
    exact (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ₁)).mul
      (continuousOn_finsetSum _ fun j _ => Complex.continuous_conj.comp_continuousOn (h_log_bound_12 j))
  set R : ℝ := ∫ y in Ω, ‖∑ j, complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) with r_def
  have h_ev_eq : IntegrableOn (fun y => ‖∑ j, complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y)) Ω := by
    refine (memLp_one_iff_integrable.1 (memLp_compactly_supported_continuous 1 sym_implies hK tsupport_subset_x ?_ ?_)).integrableOn
    · exact ((continuous_norm.comp_continuousOn (continuousOn_finsetSum _ fun j _ => h_log_bound_12 j)).pow 2).mul
        (Real.continuous_exp.comp_continuousOn hφ₁)
    · intro y hy
      have : ∀ j, complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j) = 0 := fun j =>
        second_directional_derivative_zero_outside_support y (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _
      simp [this]
  have log_bound_3 : top_val Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal R := by
    rw [r_def, ofReal_integral_eq_lintegral_ofReal h_ev_eq (ae_of_all _ fun y => by positivity)]
    refine setLIntegral_congr_fun h_measurable_set fun y _ => ?_
    congr 1
    simp only [t_def]
    rw [← map_sum, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simp only [Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat]
    have e : Real.exp (φ y - 2 * ψ y) ^ 2 * Real.exp (-(φ y - 2 * ψ y)) = Real.exp (φ y - 2 * ψ y) := by
      rw [sq, mul_assoc, ← Real.exp_add]
      simp
    linear_combination (‖∑ j, complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j)‖ ^ 2) * e
  have hT : ∀ ϑ, compact_support_test_function Ω ϑ → ∫ y in Ω, (∑ j, α' y j * complex_anti_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
    intro ϑ h_threshold_pos
    have ha : ∫ y in Ω, (∑ j, α' y j * complex_anti_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ⟪B ⟨ϑ, h_threshold_pos⟩, A'⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, h_threshold_pos⟩).coeFn_toLp] with y hy
      simp only [b_def]
      rw [hy, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [h_vec_def, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj, h_alpha_prime_def]
      have e1 : w₂ y / 2 + -(φ y - ψ y) = -(w₂ y) / 2 := by simp only [def_w2]; ring
      have e : (Real.exp (w₂ y / 2) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = (Real.exp (-(w₂ y) / 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, e1]
      linear_combination ((A' : complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n)) y i * complex_anti_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation i)) * e
    have hc' : ⟪B ⟨ϑ, h_threshold_pos⟩, A⟫_ℂ = ∫ y in Ω, -∑ i, conj (θ i y) * complex_anti_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation i) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, h_threshold_pos⟩).coeFn_toLp, hav.coeFn_toLp] with y hy hy'
      simp only [b_def, ha_def_2]
      rw [hy, hy', PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [h_vec_def, h_vec_def_2, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj]
      linear_combination (-(conj (θ i y)) * complex_anti_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation i)) * exp_neg_half_mul_exp_half (w₂ y)
    have h_integrable_chi_q : ∀ i, Integrable (fun y => conj (θ i y) * complex_anti_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation i)) := fun i => by
      refine memLp_one_iff_integrable.1 (memLp_compactly_supported_continuous 1 sym_implies (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp (hθ i).1.continuous).mul
          (continuousOn_univ.1 (continuousOn_lp_compact_support_bilinear_3 isOpen_univ h_threshold_pos.1.contDiffOn _))).continuousOn
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
    have h_integrable_product : ∀ i, Integrable (fun y => conj (complex_holomorphic_derivative (θ i) y (standard_basis_vector_main_multivariable_approximation i)) * ϑ y) := fun i => by
      refine memLp_one_iff_integrable.1 (memLp_compactly_supported_continuous 1 sym_implies (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp
          (continuousOn_univ.1 (continuousOn_lp_compact_support_bilinear_2 isOpen_univ (hθ i).1.contDiffOn _))).mul
          h_threshold_pos.1.continuous).continuousOn
      · intro y hy
        simp [second_directional_derivative_zero_outside_support y hy]
    have h_integral_swap : ∀ i, ∫ y, conj (θ i y) * complex_anti_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation i) = -∫ y, conj (complex_holomorphic_derivative (θ i) y (standard_basis_vector_main_multivariable_approximation i)) * ϑ y :=
      fun i => by
        rw [integration_by_parts_frechet_deriv sym_implies ((conj_test_function (hθ i)).1.of_le (by simp)).contDiffOn h_threshold_pos (standard_basis_vector_main_multivariable_approximation i)]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [fderiv_conj_eq_conj_fderiv ((hθ i).1.differentiable (by simp) y)]
    calc _ = ⟪B ⟨ϑ, h_threshold_pos⟩, A'⟫_ℂ := ha
      _ = ⟪B ⟨ϑ, h_threshold_pos⟩, A⟫_ℂ := (hA2 _).symm
      _ = ∫ y in Ω, -∑ i, conj (θ i y) * complex_anti_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation i) := hc'
      _ = ∫ y, -∑ i, conj (θ i y) * complex_anti_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation i) := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
          have : ∀ i, θ i y = 0 := fun i =>
            image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
          simp [this]
      _ = ∑ i, ∫ y, conj (complex_holomorphic_derivative (θ i) y (standard_basis_vector_main_multivariable_approximation i)) * ϑ y := by
          rw [integral_neg, integral_finsetSum _ fun i _ => h_integrable_chi_q i]
          simp only [h_integral_swap, Finset.sum_neg_distrib, neg_neg]
      _ = ∫ y, ∑ i, conj (complex_holomorphic_derivative (θ i) y (standard_basis_vector_main_multivariable_approximation i)) * ϑ y :=
          (integral_finsetSum _ fun i _ => h_integrable_product i).symm
      _ = ∫ y in Ω, ∑ i, conj (complex_holomorphic_derivative (θ i) y (standard_basis_vector_main_multivariable_approximation i)) * ϑ y := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
          simp [image_eq_zero_of_notMem_tsupport (fun h => hy (h_threshold_pos.2.2 h))]
      _ = _ := by
          refine setIntegral_congr_fun h_measurable_set fun y _ => ?_
          simp only [t_def]
          have e : (Real.exp (φ y - 2 * ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]
            simp
          rw [← Finset.sum_mul]
          linear_combination (-((∑ i, conj (complex_holomorphic_derivative (θ i) y (standard_basis_vector_main_multivariable_approximation i))) * ϑ y)) * e
  have hS : ∀ ϑ, compact_support_test_function Ω ϑ → ∀ j k, ∫ y in Ω, (α' y k * complex_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation j) - α' y j * complex_holomorphic_derivative ϑ y (standard_basis_vector_main_multivariable_approximation k)) = 0 := by
    intro ϑ h_threshold_pos j k
    have h0 : ⟪D (⟨ϑ, h_threshold_pos⟩, j, k), A'⟫_ℂ = 0 :=
      (Submodule.span ℂ (Set.range D)).inner_right_of_mem_orthogonal
        (Submodule.subset_span ⟨(⟨ϑ, h_threshold_pos⟩, j, k), rfl⟩) a_star_proj_mem
    rw [h_inner_product_integral] at h0
    rw [← h0]
    congr 1
    ext y
    simp only [h_alpha_prime_def]
    ring
  have hL := laplacian_lintegral_bound hW sym_implies h_cont_diff_8 (fun y hy v => (h_finite_dim y hy).2 v |>.1) hφ hψ h_main_hypothesis η b hη eta_bound_3 h_eta_eq α' t
    hα ht top_val_lt_top (log_bound_3 ▸ ENNReal.ofReal_lt_top) hT hS
  have integrable_derivative : ∀ i, Integrable (fun y => complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation i) * θ i y) := fun i => by
    refine memLp_one_iff_integrable.1 (memLp_compactly_supported_continuous 1 sym_implies (hθ i).2.1 (hθ i).2.2 ?_ ?_)
    · exact (continuousOn_lp_compact_support_bilinear_2 sym_implies hgs _).mul (hθ i).1.continuous.continuousOn
    · intro y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have h_pair_data : ‖∑ j, ∫ y, complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * θ j y‖ = ‖⟪equivariant_function_weight, A⟫_ℂ‖ := by
    have h : ⟪equivariant_function_weight, A⟫_ℂ = -conj (∑ j, ∫ y, complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * θ j y) := by
      calc ⟪equivariant_function_weight, A⟫_ℂ = ∫ y in Ω, -conj (∑ j, complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * θ j y) := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hfv.coeFn_toLp, hav.coeFn_toLp] with y hy hy'
            simp only [equiv_weight_def, ha_def_2]
            rw [hy, hy', PiLp.inner_apply, map_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [holomorphic_deriv_bound, h_vec_def_2, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul,
              Complex.conj_ofReal]
            linear_combination (-(conj (complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation i)) * conj (θ i y))) *
              exp_neg_half_mul_exp_half (w₂ y)
        _ = ∫ y, -conj (∑ j, complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * θ j y) := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
            have : ∀ i, θ i y = 0 := fun i =>
              image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
            simp [this]
        _ = _ := by rw [integral_neg, integral_conj, integral_finsetSum _ fun i _ => integrable_derivative i]
    rw [h, norm_neg, Complex.norm_conj]
  have valuation_subring_integrality_6 : ‖⟪equivariant_function_weight, A'⟫_ℂ‖ₑ ^ 2 ≤ top_val Ω F (φ - 2 • ψ) *
      ∫⁻ y in Ω, ENNReal.ofReal (complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α' y) * Real.exp (-φ y)) := by
    set a : complex_vector_main_multivariable_approximation n → ℝ := fun y => F y * Real.exp (-(φ y - 2 * ψ y)) with ha_def
    set c : complex_vector_main_multivariable_approximation n → ℝ := fun y => complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α' y) * Real.exp (-φ y) with h_c_def_3
    have existence_special_eigenvector : ∀ᵐ y ∂(volume.restrict Ω), ‖⟪(equivariant_function_weight : complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n)) y,
        (A' : complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ‖ₑ ≤
        ENNReal.ofReal (Real.sqrt (a y)) * ENNReal.ofReal (Real.sqrt (c y)) := by
      filter_upwards [hfv.coeFn_toLp, ae_restrict_mem h_measurable_set] with y hy h_y_in_omega
      simp only [equiv_weight_def]
      rw [hy, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have a'_y_eq : ∀ i, (A' : complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n)) y i =
          (Real.exp (-(w₂ y) / 2) : ℂ) * α' y i := by
        intro i
        simp only [h_alpha_prime_def]
        rw [← mul_assoc, exp_neg_half_mul_exp_half, one_mul]
      have hinner : ⟪integrated_slice_measure y, (A' : complex_vector_main_multivariable_approximation n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ =
          (Real.exp (-(w₂ y)) : ℂ) * conj (complex_holomorphic_derivative g y (α' y)) := by
        rw [PiLp.inner_apply, sesqform_expand_finsupp, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [holomorphic_deriv_bound, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
          Complex.conj_conj, a'_y_eq]
        have e : (Real.exp (-(w₂ y) / 2) : ℂ) * (Real.exp (-(w₂ y) / 2) : ℂ) = (Real.exp (-(w₂ y)) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          congr 2
          ring
        linear_combination (conj (complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation i)) * α' y i) * e
      rw [hinner, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      obtain ⟨hF0, fiber_property⟩ := h_finite_dim y h_y_in_omega
      obtain ⟨h_last_bound, hdb⟩ := fiber_property (α' y)
      have h1 : ‖complex_holomorphic_derivative g y (α' y)‖ ≤ Real.sqrt (F y * complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α' y)) := Real.le_sqrt_of_sq_le hdb
      have hex : Real.exp (-(φ y - 2 * ψ y)) * Real.exp (-φ y) = Real.exp (-(w₂ y)) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [def_w2]
        ring
      have hac : a y * c y = (F y * complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α' y)) * Real.exp (-(w₂ y)) ^ 2 := by
        simp only [ha_def, h_c_def_3]
        linear_combination (F y * complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α' y)) * hex
      rw [← Real.sqrt_mul (mul_nonneg hF0 (Real.exp_pos _).le), hac,
        Real.sqrt_mul (mul_nonneg hF0 h_last_bound), Real.sqrt_sq (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have exp_nilpotent_intertiner : ∀ u : complex_vector_main_multivariable_approximation n → ℝ, ContinuousOn u Ω →
        AEStronglyMeasurable (fun y => Real.exp (u y)) (volume.restrict Ω) := fun u hu =>
      (Real.continuous_exp.comp_continuousOn hu).aestronglyMeasurable h_measurable_set
    have integrality_from_condition : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (a y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        ((hFc.aestronglyMeasurable h_measurable_set).mul (exp_nilpotent_intertiner _ hφ₁.neg)).aemeasurable)
    have hL2 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ₀) y) Ω :=
      (h_cont_diff_8.fderiv_of_isOpen sym_implies (m := 1) (by simp)).continuousOn_fderiv_of_isOpen sym_implies le_rfl
    have hlm : AEStronglyMeasurable (fun y => complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α' y)) (volume.restrict Ω) := by
      have h_lift_preserves_pair := (hL2.aestronglyMeasurable h_measurable_set).prodMk hα
      have hcont : Continuous (fun p : (complex_vector_main_multivariable_approximation n →L[ℝ] complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) × complex_vector_main_multivariable_approximation n =>
          (p.1 p.2 p.2 + p.1 (I • p.2) (I • p.2)) / 4) := by fun_prop
      refine (hcont.comp_aestronglyMeasurable h_lift_preserves_pair).congr (ae_of_all _ fun y => ?_)
      simp only [complex_hessian_quadratic_form_main_multivariable_approximation]
    have unitary_inverse_product : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (c y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        (hlm.mul (exp_nilpotent_intertiner _ hφ.continuousOn.neg)).aemeasurable)
    have hsq : ∀ x : ℝ, ENNReal.ofReal (Real.sqrt x) ^ (2 : ℝ) = ENNReal.ofReal x := by
      intro x
      rcases le_total 0 x with hx | hx
      · rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
          Real.sq_sqrt hx]
      · rw [Real.sqrt_eq_zero'.2 hx, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx,
          ENNReal.zero_rpow_of_pos (by norm_num)]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) Real.HolderConjugate.two_two integrality_from_condition unitary_inverse_product
    simp only [Pi.mul_apply, hsq] at hH
    have first_map_eq : ‖⟪equivariant_function_weight, A'⟫_ℂ‖ₑ ≤ (top_val Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
        (∫⁻ y in Ω, ENNReal.ofReal (complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ)) := by
      rw [L2.inner_def]
      refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae existence_special_eigenvector).trans ?_)
      refine hH.trans (le_of_eq ?_)
      congr 2
      refine lintegral_congr fun y => ?_
      simp [ha_def, nsmul_eq_mul]
    calc ‖⟪equivariant_function_weight, A'⟫_ℂ‖ₑ ^ 2 ≤ ((top_val Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ y in Ω, ENNReal.ofReal (complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ))) ^ 2 :=
          pow_le_pow_left' first_map_eq 2
      _ = _ := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  have r_nonneg : 0 ≤ R := setIntegral_nonneg h_measurable_set fun y _ => by positivity
  have h_aux_3 : ENNReal.ofReal (‖⟪equivariant_function_weight, A'⟫_ℂ‖ ^ 2) ≤
      ENNReal.ofReal (2 * (top_val Ω F (φ - 2 • ψ)).toReal * R) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine valuation_subring_integrality_6.trans ?_
    calc top_val Ω F (φ - 2 • ψ) * ∫⁻ y in Ω, ENNReal.ofReal (complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α' y) * Real.exp (-φ y))
        ≤ top_val Ω F (φ - 2 • ψ) * (2 * ENNReal.ofReal R) := by
          rw [← log_bound_3]
          gcongr
      _ = ENNReal.ofReal (2 * (top_val Ω F (φ - 2 • ψ)).toReal * R) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_toReal hM.ne, ENNReal.ofReal_ofNat]
          ring
  rw [h_pair_data, hA1]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h_aux_3

end bounded_height_framework.main_multivariable_approximation.lp_compact_support_bilinear
