import Proofs.cone_analytic_jacobian

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.quadratic_defect_and_norm_estimates

variable {N : ℕ}

private lemma local_congruence_quadratic_defect_and_norm_estimates {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : complex_hessian_quadratic_form_main_multivariable_approximation f y v = complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [h.fderiv.fderiv_eq]

private lemma contdiff_at {ψ : complex_vector_main_multivariable_approximation N → ℝ} (hψ : smooth_scale_invariant ψ) {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 ψ y :=
  (hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma second_form_quadratic_scaling (hL : second_derivative_axioms) {ψ : complex_vector_main_multivariable_approximation N → ℝ} (hψ : smooth_scale_invariant ψ) {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : complex_vector_main_multivariable_approximation N) : complex_hessian_quadratic_form_main_multivariable_approximation ψ (c • y) (c • V) = complex_hessian_quadratic_form_main_multivariable_approximation ψ y V := by
  set L : complex_vector_main_multivariable_approximation N →L[ℂ] complex_vector_main_multivariable_approximation N := c • ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation N) with hessian_def
  have ps_eq_z : ∀ z, L z = c • z := fun z => by simp [hessian_def]
  have hcomp : ψ ∘ L = ψ := funext fun z => by simp [ps_eq_z, hψ.2 c z hc]
  have key := hL.2.1 (complex_vector_main_multivariable_approximation N) (complex_vector_main_multivariable_approximation N) ψ L y V (by rw [ps_eq_z]; exact contdiff_at hψ (smul_ne_zero hc hy))
    (L.analyticAt y)
  rw [hcomp, L.fderiv, ps_eq_z, ps_eq_z] at key
  exact key.symm

private lemma direction_invariance (hL : second_derivative_axioms) {ψ : complex_vector_main_multivariable_approximation N → ℝ} (hψ : smooth_scale_invariant ψ) {y : complex_vector_main_multivariable_approximation N}
    (hy : y ≠ 0) (a : ℂ) (V : complex_vector_main_multivariable_approximation N) : complex_hessian_quadratic_form_main_multivariable_approximation ψ y (a • y + V) = complex_hessian_quadratic_form_main_multivariable_approximation ψ y V := by
  set Φ : ℂ × ℂ → complex_vector_main_multivariable_approximation N := fun q => (1 + q.1) • y + ((1 + q.1) * q.2) • V with hΦ
  set P : ℂ × ℂ → complex_vector_main_multivariable_approximation N := fun q => y + q.2 • V with hP
  have h_nat_degree_le : HasFDerivAt Φ ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight y +
      ((1 + (0 : ℂ × ℂ).1) • ContinuousLinearMap.snd ℂ ℂ ℂ +
        (0 : ℂ × ℂ).2 • ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) := by
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => 1 + q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (0 : ℂ × ℂ) :=
      (hasFDerivAt_fst).const_add 1
    exact (h1.smul_const y).add ((h1.mul hasFDerivAt_snd).smul_const V)
  have h_divides : HasFDerivAt P ((ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) :=
    (hasFDerivAt_snd.smul_const V).const_add y
  have hu : AnalyticAt ℂ (fun q : ℂ × ℂ => 1 + q.1) 0 := analyticAt_const.add analyticAt_fst
  have phi_cont_diff : AnalyticAt ℂ Φ 0 :=
    (hu.smul analyticAt_const).add ((hu.mul analyticAt_snd).smul analyticAt_const)
  have hPa : AnalyticAt ℂ P 0 := analyticAt_const.add (analyticAt_snd.smul analyticAt_const)
  have phi_zero : Φ 0 = y := by simp [hΦ]
  have hP0 : P 0 = y := by simp [hP]
  have e1 := hL.2.1 (ℂ × ℂ) (complex_vector_main_multivariable_approximation N) ψ Φ 0 (a, 1) (by rw [phi_zero]; exact contdiff_at hψ hy) phi_cont_diff
  have e2 := hL.2.1 (ℂ × ℂ) (complex_vector_main_multivariable_approximation N) ψ P 0 (a, 1) (by rw [hP0]; exact contdiff_at hψ hy) hPa
  rw [h_nat_degree_le.fderiv, phi_zero] at e1
  rw [h_divides.fderiv, hP0] at e2
  have aeval_height_bound_height_valuation_bounds : ψ ∘ Φ =ᶠ[𝓝 0] ψ ∘ P := by
    have kernel_nonzero : ∀ᶠ q : ℂ × ℂ in 𝓝 0, 1 + q.1 ≠ 0 :=
      (continuous_const.add continuous_fst).continuousAt.eventually_ne (by simp)
    filter_upwards [kernel_nonzero] with q hq
    have : Φ q = (1 + q.1) • P q := by
      simp only [hΦ, hP, smul_add, mul_smul]
    simp only [Function.comp, this, hψ.2 _ _ hq]
  have eval_rename_sum_inr_eq_aeval_map := local_congruence_quadratic_defect_and_norm_estimates aeval_height_bound_height_valuation_bounds (a, 1)
  simp at e1 e2
  rw [← e1, ← e2, eval_rename_sum_inr_eq_aeval_map]

private lemma norm_sq_le_quadratic_form_cone_bound_implication_chain (V : complex_vector_main_multivariable_approximation N) : ‖V‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation V := by
  have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ‖V‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation V) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖V j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖V‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation V) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = squared_norm_sum_main_multivariable_approximation V := Real.sq_sqrt h0

private lemma norm_sq_smul_norm_sq_properties_and_scaling (c : ℂ) (y : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • y) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation y := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma quadratic_form_eq_inner_product (y : complex_vector_main_multivariable_approximation N) : star y ⬝ᵥ y = (squared_norm_sum_main_multivariable_approximation y : ℂ) := by
  simp only [dotProduct, squared_norm_sum_main_multivariable_approximation, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Complex.conj_mul' (y i)

private lemma norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have : 0 < ‖y i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem bounded_by_quadratic_defect_and_norm_estimates (hL : second_derivative_axioms) (hG : weight_bound_properties) {N : ℕ} (ψ : complex_vector_main_multivariable_approximation N → ℝ)
    (hψ : smooth_scale_invariant ψ) : ∃ K : ℝ, ∀ y : complex_vector_main_multivariable_approximation N, y ≠ 0 → ∀ V, |complex_hessian_quadratic_form_main_multivariable_approximation ψ y V| ≤ K * normalized_schur_complement y V := by
  set S : Set (complex_vector_main_multivariable_approximation N) := {y | squared_norm_sum_main_multivariable_approximation y = 1} with h_s_def_3
  have analytic_at_squared_norm : Continuous (fun y : complex_vector_main_multivariable_approximation N => squared_norm_sum_main_multivariable_approximation y) := by
    unfold squared_norm_sum_main_multivariable_approximation; fun_prop
  have hS : IsCompact S := by
    refine isCompact_of_isClosed_isBounded (isClosed_eq analytic_at_squared_norm continuous_const) ?_
    refine (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : complex_vector_main_multivariable_approximation N) 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖y‖ ^ 2 ≤ 1 := (norm_sq_le_quadratic_form_cone_bound_implication_chain y).trans (le_of_eq hy)
    nlinarith [norm_nonneg y]
  have hS0 : S ⊆ {0}ᶜ := fun y hy h0 => by
    simp only [mem_singleton_iff] at h0
    simp [h_s_def_3, h0, squared_norm_sum_main_multivariable_approximation] at hy
  have hcont : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ ψ) y) {0}ᶜ :=
    (hψ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by simp)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton (by simp)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hcont.mono hS0)
  have h_sphere_subset : ∀ y ∈ S, ∀ W : complex_vector_main_multivariable_approximation N, |complex_hessian_quadratic_form_main_multivariable_approximation ψ y W| ≤ M / 2 * squared_norm_sum_main_multivariable_approximation W := by
    intro y hy W
    set D := fderiv ℝ (fderiv ℝ ψ) y
    have h_deriv_integrable : ‖(I • W : complex_vector_main_multivariable_approximation N)‖ = ‖W‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : |D W W| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs]; exact D.le_opNorm₂ W W
    have h2 : |D (I • W) (I • W)| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs, ← h_deriv_integrable]; exact D.le_opNorm₂ _ _
    have hD : ‖D‖ ≤ M := hM y hy
    have hW := norm_sq_le_quadratic_form_cone_bound_implication_chain W
    have h_main_hypothesis_2 : complex_hessian_quadratic_form_main_multivariable_approximation ψ y W = (D W W + D (I • W) (I • W)) / 4 := rfl
    rw [h_main_hypothesis_2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h3 : |D W W + D (I • W) (I • W)| ≤ 2 * (‖D‖ * ‖W‖ ^ 2) := by
      calc _ ≤ |D W W| + |D (I • W) (I • W)| := abs_add_le _ _
        _ ≤ _ := by nlinarith
    have h4 : ‖D‖ * ‖W‖ ^ 2 ≤ M * squared_norm_sum_main_multivariable_approximation W := by
      have : 0 ≤ ‖D‖ := norm_nonneg _
      calc ‖D‖ * ‖W‖ ^ 2 ≤ ‖D‖ * squared_norm_sum_main_multivariable_approximation W := mul_le_mul_of_nonneg_left hW this
        _ ≤ M * squared_norm_sum_main_multivariable_approximation W := mul_le_mul_of_nonneg_right hD ((sq_nonneg _).trans hW)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have h_approx_bound_15 : ∀ y ∈ S, ∀ V : complex_vector_main_multivariable_approximation N, |complex_hessian_quadratic_form_main_multivariable_approximation ψ y V| ≤ M / 2 * normalized_schur_complement y V := by
    intro y hy V
    have hy0 : y ≠ 0 := fun h => hS0 hy (by simp [h])
    set a := star y ⬝ᵥ V
    set W := V - a • y with hW
    have hVW : V = a • y + W := by rw [hW]; abel
    have h_vanishing_ext : star y ⬝ᵥ W = 0 := by
      rw [hW, dotProduct_sub, dotProduct_smul, quadratic_form_eq_inner_product, show squared_norm_sum_main_multivariable_approximation y = 1 from hy]
      simp [a]
    have schur_complement_nonneg : normalized_schur_complement y V = squared_norm_sum_main_multivariable_approximation W := by
      have := (hG N 0).2 y hy0
      have e := (this.2 W).2.2.2 1 a one_ne_zero
      rw [one_smul, one_smul, add_comm] at e
      rw [hVW, e]
      simp only [normalized_schur_complement, h_vanishing_ext, norm_zero, show squared_norm_sum_main_multivariable_approximation y = 1 from hy]
      ring
    rw [schur_complement_nonneg, hVW, direction_invariance hL hψ hy0]
    exact h_sphere_subset y hy W
  refine ⟨M / 2, fun y hy V => ?_⟩
  have hp := norm_pos_on_sphere hy
  set r := Real.sqrt (squared_norm_sum_main_multivariable_approximation y)
  have hr : 0 < r := Real.sqrt_pos.2 hp
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have h_smul_eq : c • y ∈ S := by
    show squared_norm_sum_main_multivariable_approximation (c • y) = 1
    rw [norm_sq_smul_norm_sq_properties_and_scaling]
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_pow,
      Real.sq_sqrt hp.le, r]
    exact inv_mul_cancel₀ hp.ne'
  have e1 := second_form_quadratic_scaling hL hψ hy hc V
  have e2 := (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc
  rw [zero_smul, add_zero] at e2
  rw [← e1, ← e2]
  exact h_approx_bound_15 _ h_smul_eq _

end bounded_height_framework.main_multivariable_approximation.quadratic_defect_and_norm_estimates
