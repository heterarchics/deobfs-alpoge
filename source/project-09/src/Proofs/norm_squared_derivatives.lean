import Proofs.subharmonic_viscosity

noncomputable section
open Metric Set Filter Topology
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.norm_squared_derivatives
open bounded_height_framework.main_multivariable_approximation

private theorem contDiff1_sum_finite {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} (s : Finset ι)
    (f : ι → E → ℝ) {y : E} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y) (v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => ∑ i ∈ s, f i z) y v = ∑ i ∈ s, complex_hessian_quadratic_form_main_multivariable_approximation (f i) y v := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ z in 𝓝 y, ∀ i ∈ s, DifferentiableAt ℝ (f i) z := by
    rw [Filter.eventually_all_finset]
    intro i hi
    filter_upwards [(hf i hi).eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h1 : (fderiv ℝ (fun z => ∑ i ∈ s, f i z)) =ᶠ[𝓝 y] fun z => ∑ i ∈ s, fderiv ℝ (f i) z := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with z hz
    exact fderiv_fun_sum hz
  have h2 : fderiv ℝ (fderiv ℝ (fun z => ∑ i ∈ s, f i z)) y = ∑ i ∈ s, fderiv ℝ (fderiv ℝ (f i)) y := by
    rw [h1.fderiv_eq]
    exact fderiv_fun_sum fun i hi => ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, h2, FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_div, Finset.sum_add_distrib]

private def mv_polynomial_var_image {n : ℕ} (j : Fin n) : complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation 1 :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj j

private theorem norm_squared_via_projection {n : ℕ} (j : Fin n) (y : complex_vector_main_multivariable_approximation n) : squared_norm_sum_main_multivariable_approximation (mv_polynomial_var_image j y) = ‖y j‖ ^ 2 := by
  simp [squared_norm_sum_main_multivariable_approximation, mv_polynomial_var_image]

private theorem smooth_2 (m : ℕ) : ContDiff ℝ ∞ (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation m → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem norm_squared_nonneg {m : ℕ} (u : complex_vector_main_multivariable_approximation m) : 0 ≤ squared_norm_sum_main_multivariable_approximation u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem deriv_inverse_quadratic {R t : ℝ} (ht : t < R ^ 2) :
    HasDerivAt (fun s => (R ^ 2 - s)⁻¹) ((R ^ 2 - t) ^ 2)⁻¹ t := by
  have h := ((hasDerivAt_id t).const_sub (R ^ 2)).inv (sub_ne_zero.2 (ne_of_gt ht))
  convert h using 1
  · ext s
    simp
  · simp

private theorem deriv_inverse_quadratic_squared {R t : ℝ} (ht : t < R ^ 2) :
    HasDerivAt (fun s => ((R ^ 2 - s) ^ 2)⁻¹) (2 * (R ^ 2 - t) / ((R ^ 2 - t) ^ 2) ^ 2) t := by
  have kernel_nonzero : (R ^ 2 - t) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (ne_of_gt ht))
  have h1 : HasDerivAt (fun s => R ^ 2 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (R ^ 2)
  have h3 := (h1.pow 2).inv kernel_nonzero
  convert h3 using 1
  norm_num

private theorem deriv_inverse_quadratic_nonneg {R t : ℝ} (ht : t < R ^ 2) :
    0 ≤ deriv (fun s => (R ^ 2 - s)⁻¹) t := by
  rw [(deriv_inverse_quadratic ht).deriv]
  positivity

private theorem second_deriv_inverse_quadratic_nonneg {R t : ℝ} (ht : t < R ^ 2) :
    0 ≤ deriv (deriv fun s => (R ^ 2 - s)⁻¹) t := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : deriv (fun s => (R ^ 2 - s)⁻¹) =ᶠ[𝓝 t] fun s => ((R ^ 2 - s) ^ 2)⁻¹ := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (deriv_inverse_quadratic hs).deriv
  rw [homogeneous_form_eval_diophantine_approximation_main_2.deriv_eq, (deriv_inverse_quadratic_squared ht).deriv]
  have : 0 < R ^ 2 - t := sub_pos.2 ht
  positivity

theorem ball_is_open (hL : second_derivative_axioms) {n : ℕ} {R : ℝ} (hR : 0 < R) :
    admissible_exhaustion (ball (0 : complex_vector_main_multivariable_approximation n) R) := by
  obtain ⟨-, hcomp, hchain, analytic_at_squared_norm⟩ := hL
  set χ : ℝ → ℝ := fun s => (R ^ 2 - s)⁻¹ with hχ
  set f : Fin n → complex_vector_main_multivariable_approximation n → ℝ := fun j => squared_norm_sum_main_multivariable_approximation ∘ mv_polynomial_var_image j with hf
  have norm_sq_eq_3 : ∀ j y, f j y = ‖y j‖ ^ 2 := fun j y => norm_squared_via_projection j y
  have h_cont_diff_infinity : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
    (smooth_2 1).comp ((mv_polynomial_var_image j).contDiff.restrict_scalars ℝ)
  have hlt : ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) R, ∀ j, f j y < R ^ 2 := by
    intro y hy j
    rw [norm_sq_eq_3]
    have h1 : ‖y j‖ < R := lt_of_le_of_lt (norm_le_pi_norm y j) (by simpa using hy)
    exact pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
  have h_cont_diff_2 : ∀ t, t < R ^ 2 → ContDiffAt ℝ ∞ χ t := fun t ht =>
    (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 (ne_of_gt ht))
  have log_height_bound : ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) R, ∀ j, ContDiffAt ℝ ∞ (χ ∘ f j) y := fun y hy j =>
    (h_cont_diff_2 _ (hlt y hy j)).comp y (h_cont_diff_infinity j).contDiffAt
  refine ⟨isOpen_ball, fun y => ∑ j, (χ ∘ f j) y, ?_, ?_, ?_⟩
  · intro y hy
    exact (ContDiffAt.sum fun j _ => log_height_bound y hy j).contDiffWithinAt
  · intro y hy v
    rw [contDiff1_sum_finite Finset.univ (fun j => χ ∘ f j) (fun j _ => (log_height_bound y hy j).of_le (by simp))]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [hchain (complex_vector_main_multivariable_approximation n) χ (f j) y v ((h_cont_diff_infinity j).contDiffAt.of_le (by simp))
      ((h_cont_diff_2 _ (hlt y hy j)).of_le (by simp))]
    have h_main_hypothesis : 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation (f j) y v := by
      rw [hf, hcomp (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation 1) squared_norm_sum_main_multivariable_approximation (mv_polynomial_var_image j) y v ((smooth_2 1).contDiffAt.of_le (by simp))
        ((mv_polynomial_var_image j).analyticAt y), (analytic_at_squared_norm 1 _ _).1]
      exact norm_squared_nonneg _
    have := deriv_inverse_quadratic_nonneg (hlt y hy j)
    have := second_deriv_inverse_quadratic_nonneg (hlt y hy j)
    positivity
  · intro a
    set A := max a 1 with hA
    set r := Real.sqrt (R ^ 2 - A⁻¹) with hr
    have h_num_ne_zero : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hrR : r < R := (Real.sqrt_lt' hR).2 (by have := inv_pos.2 h_num_ne_zero; linarith)
    have hsub : {y ∈ ball (0 : complex_vector_main_multivariable_approximation n) R | ∑ j, (χ ∘ f j) y ≤ a} ⊆ closedBall 0 r := by
      rintro y ⟨hy, hya⟩
      rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      have hpos : ∀ k, 0 < R ^ 2 - f k y := fun k => sub_pos.2 (hlt y hy k)
      have hle : (χ ∘ f j) y ≤ A := by
        refine le_trans ?_ (le_trans hya (le_max_left _ _))
        exact Finset.single_le_sum (f := fun k => (χ ∘ f k) y)
          (fun k _ => inv_nonneg.2 (hpos k).le) (Finset.mem_univ j)
      have h2 : A⁻¹ ≤ R ^ 2 - f j y := by
        have := (inv_le_comm₀ (hpos j) h_num_ne_zero).1 hle
        exact this
      rw [norm_sq_eq_3] at h2
      have h3 := Real.abs_le_sqrt (x := ‖y j‖) (y := R ^ 2 - A⁻¹) (by linarith)
      rwa [abs_of_nonneg (norm_nonneg _)] at h3
    have hcont : ContinuousOn (fun y => ∑ j, (χ ∘ f j) y) (closedBall (0 : complex_vector_main_multivariable_approximation n) r) := by
      intro y hy
      have hy' : y ∈ ball (0 : complex_vector_main_multivariable_approximation n) R := mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) hrR)
      exact (ContDiffAt.sum fun j _ => log_height_bound y hy' j).continuousAt.continuousWithinAt
    have hclosed := hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic (t := Iic a)
    refine (isCompact_closedBall (0 : complex_vector_main_multivariable_approximation n) r).of_isClosed_subset ?_ ?_
    · convert hclosed using 1
      ext y
      constructor
      · intro hy
        exact ⟨hsub hy, hy.2⟩
      · rintro ⟨hy, hya⟩
        exact ⟨mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) hrR), hya⟩
    · exact hsub

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.norm_squared_derivatives
