import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.potential_log_integral

open bounded_height_framework.main_multivariable_approximation

variable {N n : ℕ}

private lemma squared_norm_derivative_at_one (z : ℂ) : complex_hessian_quadratic_form_main_multivariable_approximation (fun w : ℂ => ‖w‖ ^ 2) z 1 = 1 := by
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [fderiv_norm_sq, ← FunLike.coe_smul, ContinuousLinearMap.fderiv]
  simp only [smul_apply, smul_eq_mul, mul_one]
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp
  norm_num

theorem log_norm_integrable_on_unit_ball_potential_log_integral (h_intro_var_23 : circle_average_identities) :
    IntegrableOn (fun z : ℂ => 2 / Real.pi * (-Real.log ‖z‖)) (ball 0 1) := by
  by_contra h
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun w : ℂ => ‖w‖ ^ 2) z :=
    fun z _ => (contDiff_norm_sq ℝ).contDiffAt
  have key := h_intro_var_23.1 _ hu
  have h1 : Real.circleAverage (fun w : ℂ => ‖w‖ ^ 2) 0 1 = 1 :=
    Real.circleAverage_const_on_circle fun w hw => by simp at hw; simp [hw]
  simp only [squared_norm_derivative_at_one, mul_one] at key
  rw [integral_undef h, h1] at key
  norm_num at key

private lemma potential_difference_linearity (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (y V : complex_vector_main_multivariable_approximation N) :
    C.submodule_x δ φ y V - C.submodule_x 0 φ y V = δ * (product_upper_set (Matrix.of (C.cone_connection_matrix y)) V + normalized_schur_complement y V) := by
  unfold cone_with_dual_gauss_kernel.submodule_x
  ring

private lemma continuous_matrix_vector_map : Continuous fun p : (Fin N → Fin N → ℂ) × complex_vector_main_multivariable_approximation N => product_upper_set (Matrix.of p.1) p.2 := by
  simp only [product_upper_set, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.of_apply]
  fun_prop

private lemma hermitian_form_continuous (height_with_unity_prepended : hermitian_majorant_and_circle_average) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) {φ : complex_vector_main_multivariable_approximation N → ℝ}
    (hφ : smooth_scale_invariant φ) {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.cone_set) :
    ContinuousOn (fun z => C.submodule_x δ φ (X z) (deriv X z)) (closedBall 0 1) := by
  obtain ⟨H, h_continuous_on, h_elimination_bound⟩ := (height_with_unity_prepended N n C δ φ hφ).1
  have hcomp : ContinuousOn (fun z => H (X z)) (closedBall 0 1) := h_continuous_on.comp hX.continuousOn hXC
  refine (continuous_matrix_vector_map.comp_continuousOn (hcomp.prodMk hX.deriv.continuousOn)).congr fun z hz => ?_
  exact ((h_elimination_bound (X z) (hXC z hz)).2 (deriv X z))

private lemma log_norm_times_potential_derivative_integrable (height_with_unity_prepended : hermitian_majorant_and_circle_average) (h_intro_var_23 : circle_average_identities) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ)
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.cone_set) :
    IntegrableOn (fun z => 2 / Real.pi * (-Real.log ‖z‖) * C.submodule_x δ φ (X z) (deriv X z)) (ball 0 1) := by
  have hc := hermitian_form_continuous height_with_unity_prepended C δ hφ hX hXC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine (log_norm_integrable_on_unit_ball_potential_log_integral h_intro_var_23).mul_bdd
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) (c := M) ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => hM z (ball_subset_closedBall hz))

theorem potential_monotone_in_delta (height_with_unity_prepended : hermitian_majorant_and_circle_average) (h_weight_bound_3 : weight_bound_properties) (h_intro_var_23 : circle_average_identities) (C : cone_with_dual_gauss_kernel N n)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {X : ℂ → complex_vector_main_multivariable_approximation N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.cone_set) :
    C.weighted_log_integral 0 φ X ≤ C.weighted_log_integral δ φ X := by
  unfold cone_with_dual_gauss_kernel.weighted_log_integral
  refine setIntegral_mono_on (log_norm_times_potential_derivative_integrable height_with_unity_prepended h_intro_var_23 C 0 hφ hX hXC)
    (log_norm_times_potential_derivative_integrable height_with_unity_prepended h_intro_var_23 C δ hφ hX hXC) measurableSet_ball fun z hz => ?_
  have nonvanishing_log_representation : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (le_of_lt (by simpa using hz))
  have hw : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) := mul_nonneg (by positivity) (by linarith)
  have hy := hXC z (ball_subset_closedBall hz)
  have hq : 0 ≤ product_upper_set (Matrix.of (C.cone_connection_matrix (X z))) (deriv X z) :=
    (Complex.nonneg_iff.1 ((C.valuation_membership_property_perturbed_var_map_bounds.2.1 (X z) hy).1.dotProduct_mulVec_nonneg (deriv X z))).1
  have hf : 0 ≤ normalized_schur_complement (X z) (deriv X z) := (((h_weight_bound_3 N 0).2 (X z) hy.1).2 (deriv X z)).2.1
  have hd := potential_difference_linearity C δ φ (X z) (deriv X z)
  have h2 : C.submodule_x 0 φ (X z) (deriv X z) ≤ C.submodule_x δ φ (X z) (deriv X z) := by
    nlinarith [mul_nonneg hδ (add_nonneg hq hf)]
  exact mul_le_mul_of_nonneg_left h2 hw

theorem schur_convexity_bound (height_with_unity_prepended : hermitian_majorant_and_circle_average) (C : cone_with_dual_gauss_kernel N n) {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ)
    {X : ℂ → complex_vector_main_multivariable_approximation N} {b : ℂ → Fin n → complex_vector_main_multivariable_approximation N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, C.matrix_submodule_retraction (X z) (Fin.cons (X z) (b z)))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1 ∧
      Real.exp (-φ (X z)) ≤ inner_product_of_up_maps_formula (Fin.cons (X z) (b z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) :
    -Real.log (inner_product_of_up_maps_formula (Fin.cons (X 0) (b 0) : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) + (n + 1) * Real.log (squared_norm_sum_main_multivariable_approximation (X 0)) ≤
      φ (X 0) + C.weighted_log_integral 0 φ X := by
  have hB : AnalyticOnNhd ℂ (fun z => (Fin.cons (X z) (b z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) (closedBall 0 1) := by
    intro z hz
    refine analyticAt_pi_iff.2 fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa using hX z hz
    · simpa using (analyticAt_pi_iff.1 (hb z hz)) j
  have hchar := (height_with_unity_prepended N n C 0 φ hφ).2.2.2 X _ hX hB hF
  have hP : ∀ z ∈ sphere (0 : ℂ) |1|,
      0 ≤ weighted_log_potential 0 φ (X z) (Fin.cons (X z) (b z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) := by
    intro z hz
    rw [abs_one] at hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hg : 0 < inner_product_of_up_maps_formula (Fin.cons (X z) (b z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) := lt_of_lt_of_le (Real.exp_pos _) h2
    have : -φ (X z) ≤ Real.log (inner_product_of_up_maps_formula (Fin.cons (X z) (b z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) :=
      (Real.le_log_iff_exp_le hg).2 h2
    simp only [weighted_log_potential, h1, Real.log_one]
    linarith
  have hav := Real.circleAverage_nonneg_of_nonneg hP
  rw [hchar]
  simp only [weighted_log_potential, add_zero, one_mul, sub_zero] at hav ⊢
  linarith

end bounded_height_framework.main_multivariable_approximation.potential_log_integral
