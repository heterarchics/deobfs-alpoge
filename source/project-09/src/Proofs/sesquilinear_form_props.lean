import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.tail_norm_sesquilinear_inequality
open bounded_height_framework.main_multivariable_approximation
variable {n : ℕ}

private def clm_tail_pi_fin : complex_vector_main_multivariable_approximation (n + 1) →L[ℂ] complex_vector_main_multivariable_approximation n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

private lemma clm_tail_coeq_fin_tail : ⇑(clm_tail_pi_fin : complex_vector_main_multivariable_approximation (n + 1) →L[ℂ] complex_vector_main_multivariable_approximation n) = Fin.tail := rfl

private lemma clm_tail_restrict_reals_eq_fin_tail :
    ⇑((clm_tail_pi_fin : complex_vector_main_multivariable_approximation (n + 1) →L[ℂ] complex_vector_main_multivariable_approximation n).restrictScalars ℝ) = Fin.tail := rfl

private lemma smooth_2 {m : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation m → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma sesqform_add_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v w : E) :
    complex_holomorphic_derivative g y (v + w) = complex_holomorphic_derivative g y v + complex_holomorphic_derivative g y w := by
  simp only [complex_holomorphic_derivative, smul_add, map_add]; ring

private lemma bilinear_smul_conj {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v : E) (c : ℂ) :
    complex_holomorphic_derivative g y (c • v) = (starRingEnd ℂ) c * complex_holomorphic_derivative g y v := by
  have h1 : c • v = c.re • v + c.im • (I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h2 : I • c • v = (-c.im) • v + c.re • (I • v) := by
    rw [← mul_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    have : I * (↑c.re + ↑c.im * I) = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hc : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * I := by
    apply Complex.ext <;> simp
  set D := fderiv ℝ g y
  have e1 : D (c • v) = c.re • D v + c.im • D (I • v) := by
    rw [h1, D.map_add, D.map_smul, D.map_smul]
  have e2 : D (I • c • v) = (-c.im) • D v + c.re • D (I • v) := by
    rw [h2, D.map_add, D.map_smul, D.map_smul]
  simp only [complex_holomorphic_derivative]
  rw [e1, e2, hc]
  simp only [Complex.real_smul]
  push_cast
  linear_combination (↑c.im * D (I • v) / 2) * Complex.I_sq

private lemma bilinear_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y : E) :
    complex_holomorphic_derivative g y 0 = 0 := by
  simp [complex_holomorphic_derivative]

private lemma sesqform_expand_finsupp {m : ℕ} (g : complex_vector_main_multivariable_approximation m → ℂ) (y v : complex_vector_main_multivariable_approximation m) :
    complex_holomorphic_derivative g y v = ∑ j, (starRingEnd ℂ) (v j) * complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) := by
  have boolean_component_weight : v = ∑ j, v j • standard_basis_vector_main_multivariable_approximation j := by
    ext i; simp [standard_basis_vector_main_multivariable_approximation, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [boolean_component_weight]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [bilinear_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sesqform_add_right, bilinear_smul_conj, ih]

private lemma finite_cauchy_schwarz_inequality {m : ℕ} (a b : Fin m → ℂ) :
    ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by
        gcongr
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private lemma directional_derivative_cauchy_schwarz {m : ℕ} (g : complex_vector_main_multivariable_approximation m → ℂ) (y v : complex_vector_main_multivariable_approximation m) :
    ‖complex_holomorphic_derivative g y v‖ ^ 2 ≤ (squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j)) * squared_norm_sum_main_multivariable_approximation v := by
  rw [sesqform_expand_finsupp]
  refine (finite_cauchy_schwarz_inequality _ _).trans (le_of_eq ?_)
  simp only [squared_norm_sum_main_multivariable_approximation, Complex.norm_conj]; ring


private lemma hasDerivAt_scaled_log (l : ℝ) {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y => l * Real.log (1 + y)) (l * (1 / (1 + x))) x :=
  (((hasDerivAt_id' x).const_add 1).log hx.ne').const_mul l

private lemma deriv_scaled_log_first_and_second (l : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    deriv (fun y => l * Real.log (1 + y)) x = l * (1 / (1 + x)) ∧
      deriv (deriv fun y => l * Real.log (1 + y)) x = l * (-1 / (1 + x) ^ 2) := by
  refine ⟨(hasDerivAt_scaled_log l (by linarith)).deriv, ?_⟩
  have he : (deriv fun y => l * Real.log (1 + y)) =ᶠ[𝓝 x] fun y => l * (1 + y)⁻¹ := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < x by linarith)] with y hy
    rw [(hasDerivAt_scaled_log l (by linarith [mem_Ioi.mp hy])).deriv, one_div]
  rw [he.deriv_eq]
  have h := (((hasDerivAt_id' x).const_add 1).inv (by linarith : (1 : ℝ) + x ≠ 0)).const_mul l
  exact h.deriv

private lemma log_bound_by_tail_norm_ratio (hL : second_derivative_axioms) {l : ℝ} (hl : 0 < l) (q v : complex_vector_main_multivariable_approximation (n + 1)) :
    l * squared_norm_sum_main_multivariable_approximation (Fin.tail v) / (1 + squared_norm_sum_main_multivariable_approximation (Fin.tail q)) ^ 2 ≤
      complex_hessian_quadratic_form_main_multivariable_approximation (fun q => l * Real.log (1 + squared_norm_sum_main_multivariable_approximation (Fin.tail q))) q v := by
  obtain ⟨-, h2, h3, h4⟩ := hL
  have hN : 0 ≤ squared_norm_sum_main_multivariable_approximation (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
  have hV : 0 ≤ squared_norm_sum_main_multivariable_approximation (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
  have h_cont_diff_sq_norm : ContDiff ℝ 2 (fun q : complex_vector_main_multivariable_approximation (n + 1) => squared_norm_sum_main_multivariable_approximation (Fin.tail q)) :=
    smooth_2.comp (clm_tail_pi_fin.restrictScalars ℝ).contDiff
  have h_main_hypothesis : complex_hessian_quadratic_form_main_multivariable_approximation (fun q : complex_vector_main_multivariable_approximation (n + 1) => squared_norm_sum_main_multivariable_approximation (Fin.tail q)) q v = squared_norm_sum_main_multivariable_approximation (Fin.tail v) := by
    have han : AnalyticAt ℂ (Fin.tail : complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation n) q := by
      rw [← clm_tail_coeq_fin_tail]; exact clm_tail_pi_fin.analyticAt q
    have := h2 (complex_vector_main_multivariable_approximation (n + 1)) (complex_vector_main_multivariable_approximation n) squared_norm_sum_main_multivariable_approximation Fin.tail q v smooth_2.contDiffAt han
    rw [show (fun q : complex_vector_main_multivariable_approximation (n + 1) => squared_norm_sum_main_multivariable_approximation (Fin.tail q)) = squared_norm_sum_main_multivariable_approximation ∘ Fin.tail from rfl, this]
    rw [show fderiv ℂ (Fin.tail : complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation n) q = clm_tail_pi_fin by
      rw [← clm_tail_coeq_fin_tail]; exact clm_tail_pi_fin.fderiv]
    exact (h4 n _ _).1
  have h_deriv_formula : complex_anti_holomorphic_derivative (fun z : complex_vector_main_multivariable_approximation (n + 1) => ((squared_norm_sum_main_multivariable_approximation (Fin.tail z) : ℝ) : ℂ)) q v = star (Fin.tail q) ⬝ᵥ Fin.tail v := by
    have hG : DifferentiableAt ℝ (fun z : complex_vector_main_multivariable_approximation n => (squared_norm_sum_main_multivariable_approximation z : ℂ)) (Fin.tail q) :=
      Complex.ofRealCLM.differentiableAt.comp _ (smooth_2 (k := 1)).differentiable_one.differentiableAt
    have hfd := fderiv_comp q hG ((clm_tail_pi_fin.restrictScalars ℝ).differentiableAt)
    rw [show fderiv ℝ (Fin.tail : complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation n) q = clm_tail_pi_fin.restrictScalars ℝ by
      rw [← clm_tail_restrict_reals_eq_fin_tail]; exact (clm_tail_pi_fin.restrictScalars ℝ).fderiv] at hfd
    have := (h4 n (Fin.tail q) (Fin.tail v)).2
    simp only [complex_anti_holomorphic_derivative] at this ⊢
    erw [hfd]
    exact this
  have h_cont_fderiv_3 : ContDiffAt ℝ 2 (fun x => l * Real.log (1 + x)) (squared_norm_sum_main_multivariable_approximation (Fin.tail q)) :=
    contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).log (by positivity))
  have hχ := h3 (complex_vector_main_multivariable_approximation (n + 1)) (fun x => l * Real.log (1 + x)) (fun q => squared_norm_sum_main_multivariable_approximation (Fin.tail q)) q v
    h_cont_diff_sq_norm.contDiffAt h_cont_fderiv_3
  obtain ⟨moller_column_decomposition, modular_difference_expression_derivative⟩ := deriv_scaled_log_first_and_second l hN
  rw [show (fun q : complex_vector_main_multivariable_approximation (n + 1) => l * Real.log (1 + squared_norm_sum_main_multivariable_approximation (Fin.tail q))) =
    (fun x => l * Real.log (1 + x)) ∘ (fun q => squared_norm_sum_main_multivariable_approximation (Fin.tail q)) from rfl, hχ, h_main_hypothesis, h_deriv_formula, moller_column_decomposition, modular_difference_expression_derivative]
  have hP : ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (Fin.tail q) * squared_norm_sum_main_multivariable_approximation (Fin.tail v) := by
    have := finite_cauchy_schwarz_inequality (fun i => star (Fin.tail q i)) (Fin.tail v)
    simpa [dotProduct, squared_norm_sum_main_multivariable_approximation, norm_star] using this
  set N := squared_norm_sum_main_multivariable_approximation (Fin.tail q)
  set V := squared_norm_sum_main_multivariable_approximation (Fin.tail v)
  set P := ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2
  have key : l * (1 / (1 + N)) * V + l * (-1 / (1 + N) ^ 2) * P - l * V / (1 + N) ^ 2 =
      l * (N * V - P) / (1 + N) ^ 2 := by
    field_simp; ring
  have : 0 ≤ l * (N * V - P) / (1 + N) ^ 2 :=
    div_nonneg (mul_nonneg hl.le (sub_nonneg.2 hP)) (by positivity)
  linarith

private lemma fin_tail_continuous_local_root_sections : Continuous (Fin.tail : complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation n) := by
  rw [← clm_tail_coeq_fin_tail]; exact clm_tail_pi_fin.continuous

private lemma directional_derivative_tail_composition {g : complex_vector_main_multivariable_approximation n → ℂ} {q : complex_vector_main_multivariable_approximation (n + 1)} (hg : DifferentiableAt ℝ g (Fin.tail q))
    (v : complex_vector_main_multivariable_approximation (n + 1)) : complex_holomorphic_derivative (fun q => g (Fin.tail q)) q v = complex_holomorphic_derivative g (Fin.tail q) (Fin.tail v) := by
  have hfd := fderiv_comp q hg ((clm_tail_pi_fin.restrictScalars ℝ).differentiableAt)
  rw [show fderiv ℝ (Fin.tail : complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation n) q = clm_tail_pi_fin.restrictScalars ℝ by
    rw [← clm_tail_restrict_reals_eq_fin_tail]; exact (clm_tail_pi_fin.restrictScalars ℝ).fderiv] at hfd
  simp only [complex_holomorphic_derivative]
  erw [hfd]
  rfl

theorem main_integral_inequality_on_simplex (hL : second_derivative_axioms) {Ω : Set (complex_vector_main_multivariable_approximation (n + 1))} (sym_implies : IsOpen Ω) {root : complex_vector_main_multivariable_approximation (n + 1) → ℂ}
    (bounded_integral_power_and_root : ContinuousOn root Ω) {U : Set (complex_vector_main_multivariable_approximation n)} (hUo : IsOpen U) {t : complex_vector_main_multivariable_approximation n → ℂ} (ht : ContinuousOn t U)
    (heq : ∀ q ∈ Ω, Fin.tail q ∈ U → root q = t (Fin.tail q) → ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q'))
    {y₀ : complex_vector_main_multivariable_approximation n} {r : ℝ} (hU : closedBall y₀ r ⊆ U) {g : complex_vector_main_multivariable_approximation n → ℂ} (hg : compact_support_test_function (ball y₀ r) g) {l : ℝ}
    (hl : 0 < l) :
    valuation_bound_def Ω ({q : complex_vector_main_multivariable_approximation (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q => g (Fin.tail q))
      ({q : complex_vector_main_multivariable_approximation (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q =>
        (1 + squared_norm_sum_main_multivariable_approximation (Fin.tail q)) ^ 2 / l * squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g (Fin.tail q) (standard_basis_vector_main_multivariable_approximation j))
      fun q => l * Real.log (1 + squared_norm_sum_main_multivariable_approximation (Fin.tail q)) := by
  have alg_elem_in_bot_over_alg_closed : ContDiff ℝ ∞ g := hg.1
  have height_one_spectrum_of_maximal : tsupport g ⊆ closedBall y₀ r := hg.2.2.trans ball_subset_closedBall
  have hg0 : ∀ ξ, ξ ∉ closedBall y₀ r → g ξ = 0 := fun ξ hξ =>
    image_eq_zero_of_notMem_tsupport fun h => hξ (height_one_spectrum_of_maximal h)
  have h_deriv_zero_outside : ∀ ξ, ξ ∉ closedBall y₀ r → ∀ v, complex_holomorphic_derivative g ξ v = 0 := by
    intro ξ hξ v
    have : fderiv ℝ g ξ = 0 := by
      by_contra h
      exact hξ (height_one_spectrum_of_maximal (support_fderiv_subset ℝ h))
    simp [complex_holomorphic_derivative, this]
  set S : Set (complex_vector_main_multivariable_approximation (n + 1)) := {q | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)} with h_s_def_3
  set k : complex_vector_main_multivariable_approximation n → ℝ := fun ξ => (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ 2 / l * squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g ξ (standard_basis_vector_main_multivariable_approximation j) with hk
  have transition_matrix_existence : ∀ ξ, ξ ∉ closedBall y₀ r → k ξ = 0 := by
    intro ξ hξ; simp [hk, h_deriv_zero_outside ξ hξ, squared_norm_sum_main_multivariable_approximation]
  have h_continuous_2 : ∀ m : ℕ, Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation m → ℝ) := fun m => (smooth_2 (k := 0)).continuous
  have orthogonality_condition : Continuous k := by
    have hD : ∀ j, Continuous fun ξ => complex_holomorphic_derivative g ξ (standard_basis_vector_main_multivariable_approximation j) := by
      intro j
      have hfc := alg_elem_in_bot_over_alg_closed.continuous_fderiv (by simp)
      simp only [complex_holomorphic_derivative]
      fun_prop
    have hN : Continuous fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g ξ (standard_basis_vector_main_multivariable_approximation j) := by
      simp only [squared_norm_sum_main_multivariable_approximation]; fun_prop
    simp only [hk]
    exact (((continuous_const.add (h_continuous_2 n)).pow 2).div_const l).mul hN
  have hloc : ∀ q ∈ Ω,
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] (fun q => g (Fin.tail q)) ∧
        (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] (fun q => k (Fin.tail q))) ∨
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] 0 ∧ (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] 0) := by
    intro q hq
    by_cases q_in_set : q ∈ S
    · left
      have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ q' in 𝓝 q, q' ∈ S := by
        filter_upwards [heq q hq q_in_set.1 q_in_set.2,
          fin_tail_continuous_local_root_sections.continuousAt.preimage_mem_nhds (hUo.mem_nhds q_in_set.1)] with q' h1 h2
        exact ⟨h2, h1⟩
      constructor <;> filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with q' hq' <;> simp [Set.indicator_of_mem hq']
    · right
      by_cases tail_in_u : Fin.tail q ∈ U
      · have kernel_nonzero : root q ≠ t (Fin.tail q) := fun h => q_in_set ⟨tail_in_u, h⟩
        have hc : ContinuousAt (fun q' => root q' - t (Fin.tail q')) q :=
          (bounded_integral_power_and_root.continuousAt (sym_implies.mem_nhds hq)).sub
            ((ht.continuousAt (hUo.mem_nhds tail_in_u)).comp fin_tail_continuous_local_root_sections.continuousAt)
        have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ q' in 𝓝 q, q' ∉ S := by
          filter_upwards [hc.eventually_ne (sub_ne_zero.2 kernel_nonzero)] with q' h hS'
          exact h (sub_eq_zero.2 hS'.2)
        constructor <;> filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with q' hq' <;> simp [Set.indicator_of_notMem hq']
      · have h_choose_property : Fin.tail q ∉ closedBall y₀ r := fun h => tail_in_u (hU h)
        have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ q' in 𝓝 q, (Fin.tail q' : complex_vector_main_multivariable_approximation n) ∉ closedBall y₀ r :=
          fin_tail_continuous_local_root_sections.continuousAt.preimage_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds h_choose_property)
        constructor <;> filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with q' hq' <;>
          by_cases h : q' ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h, hg0 _ hq', transition_matrix_existence _ hq']
  have hgt : ContDiff ℝ ∞ fun q : complex_vector_main_multivariable_approximation (n + 1) => g (Fin.tail q) :=
    alg_elem_in_bot_over_alg_closed.comp (clm_tail_pi_fin.restrictScalars ℝ).contDiff
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases hloc q hq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (hgt.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
    · exact (contDiff_const.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
  · refine ContDiff.contDiffOn ?_
    refine contDiff_const.mul (ContDiff.log (contDiff_const.add
      (smooth_2.comp (clm_tail_pi_fin.restrictScalars ℝ).contDiff)) fun q => ?_)
    have : 0 ≤ squared_norm_sum_main_multivariable_approximation (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    change 1 + squared_norm_sum_main_multivariable_approximation (Fin.tail q) ≠ 0
    positivity
  · intro q hq
    rcases hloc q hq with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact ((orthogonality_condition.comp fin_tail_continuous_local_root_sections).continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
    · exact (continuous_const.continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
  · intro q hq
    have hN : 0 ≤ squared_norm_sum_main_multivariable_approximation (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    have nat_degree_le_k : 0 ≤ k (Fin.tail q) := by
      simp only [hk]
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    refine ⟨Set.indicator_nonneg (fun q' _ => ?_) q, fun v => ⟨?_, ?_⟩⟩
    · have : 0 ≤ squared_norm_sum_main_multivariable_approximation (Fin.tail q') := Finset.sum_nonneg fun _ _ => by positivity
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    · have hV : 0 ≤ squared_norm_sum_main_multivariable_approximation (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
      exact le_trans (by positivity) (log_bound_by_tail_norm_ratio hL hl q v)
    · rcases hloc q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : complex_holomorphic_derivative (S.indicator fun q => g (Fin.tail q)) q v = complex_holomorphic_derivative g (Fin.tail q) (Fin.tail v) := by
          rw [← directional_derivative_tail_composition (alg_elem_in_bot_over_alg_closed.differentiable (by simp)).differentiableAt v]
          simp only [complex_holomorphic_derivative, h1.fderiv_eq]
        rw [hd, h2.eq_of_nhds]
        refine (directional_derivative_cauchy_schwarz g (Fin.tail q) (Fin.tail v)).trans ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (log_bound_by_tail_norm_ratio hL hl q v) nat_degree_le_k)
        simp only [hk]
        field_simp
      · have hd : complex_holomorphic_derivative (S.indicator fun q => g (Fin.tail q)) q v = 0 := by
          simp only [complex_holomorphic_derivative, h1.fderiv_eq]; simp
        rw [hd, h2.eq_of_nhds]
        simp

end bounded_height_framework.main_multivariable_approximation.tail_norm_sesquilinear_inequality
