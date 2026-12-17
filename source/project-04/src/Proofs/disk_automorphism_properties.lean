import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.unit_disk_automorphism

open ComplexConjugate

private theorem bilinear_form_expansion_unit_disk_automorphism (D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (x y : ℝ) :
    D (x • (1 : ℂ) + y • I) (x • (1 : ℂ) + y • I) =
      x ^ 2 * D 1 1 + x * y * (D 1 I + D I 1) + y ^ 2 * D I I := by
  simp only [map_add, map_smul, smul_eq_mul, add_apply, smul_apply]
  ring

theorem quadratic_defect_scales_by_norm_squared {u : ℂ → ℝ} {z : ℂ} (c : ℂ) : complex_hessian_quadratic_form_main_multivariable_approximation u z c = ‖c‖ ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation u z 1 := by
  set D := fderiv ℝ (fderiv ℝ u) z
  have hc : c.re • (1 : ℂ) + c.im • I = c := by apply Complex.ext <;> simp
  have hIc : (-c.im) • (1 : ℂ) + c.re • I = I • c := by apply Complex.ext <;> simp
  have h0 : (1 : ℝ) • (1 : ℂ) + (0 : ℝ) • I = 1 := by simp
  have h1 : (0 : ℝ) • (1 : ℂ) + (1 : ℝ) • I = I • (1 : ℂ) := by simp
  have e1 := bilinear_form_expansion_unit_disk_automorphism D c.re c.im
  have e2 := bilinear_form_expansion_unit_disk_automorphism D (-c.im) c.re
  have eval_rename_sum_inr_eq_aeval_map := bilinear_form_expansion_unit_disk_automorphism D 1 0
  have bounded_rational_projection_with_lifting_main_implication_chains := bilinear_form_expansion_unit_disk_automorphism D 0 1
  rw [hc] at e1
  rw [hIc] at e2
  rw [h0] at eval_rename_sum_inr_eq_aeval_map
  rw [h1] at bounded_rational_projection_with_lifting_main_implication_chains
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation]
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains, Complex.sq_norm, Complex.normSq_apply]
  ring

private def disk_automorphism (a z : ℂ) : ℂ := (z + a) / (1 + conj a * z)

private theorem disk_automorphism_denominator_nonzero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 + conj a * z ≠ 0 := by
  intro h
  have h' : conj a * z = -1 := by linear_combination h
  have h'' := congrArg norm h'
  simp only [norm_mul, Complex.norm_conj, norm_neg, norm_one] at h''
  have : ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg a)
  linarith

private theorem disk_automorphism_norm_squared_identity {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖disk_automorphism a z‖ ^ 2 - 1 = (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 := by
  have hd := disk_automorphism_denominator_nonzero ha hz
  have hd' : ‖1 + conj a * z‖ ^ 2 ≠ 0 := by positivity
  rw [disk_automorphism, norm_div, div_pow, eq_div_iff hd', sub_mul, div_mul_cancel₀ _ hd']
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

private theorem disk_automorphism_maps_closed_disk_to_closed_disk {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : ‖disk_automorphism a z‖ ≤ 1 := by
  have h := disk_automorphism_norm_squared_identity ha hz
  have hnum : (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg a])
  have : ‖disk_automorphism a z‖ ^ 2 - 1 ≤ 0 := h ▸ div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  nlinarith [norm_nonneg (disk_automorphism a z)]

private theorem disk_automorphism_maps_open_disk_to_open_disk {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖disk_automorphism a z‖ < 1 := by
  have h := disk_automorphism_norm_squared_identity ha hz.le
  have hd := disk_automorphism_denominator_nonzero ha hz.le
  have hnum : (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg a])
  have hpos : 0 < ‖1 + conj a * z‖ ^ 2 := by positivity
  have : ‖disk_automorphism a z‖ ^ 2 - 1 < 0 := h ▸ div_neg_of_neg_of_pos hnum hpos
  nlinarith [norm_nonneg (disk_automorphism a z)]

private theorem disk_automorphism_preserves_unit_circle {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖disk_automorphism a z‖ = 1 := by
  have h := disk_automorphism_norm_squared_identity ha hz.le
  rw [hz] at h
  have h2 : ‖disk_automorphism a z‖ ^ 2 = 1 ^ 2 := by
    have : (1 ^ 2 - 1 : ℝ) * (1 - ‖a‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 = 0 := by simp
    linarith
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h2

private theorem disk_automorphism_analytic {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ (disk_automorphism a) z := by
  have h1 : AnalyticAt ℂ (fun w : ℂ => w + a) z := analyticAt_id.add analyticAt_const
  have h2 : AnalyticAt ℂ (fun w : ℂ => 1 + conj a * w) z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact h1.div h2 (disk_automorphism_denominator_nonzero ha hz)

theorem maximum_principle_unit_disk (hL : second_derivative_axioms) (hG : circle_average_identities) {u : ℂ → ℝ} {M : ℝ}
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) (h_main_hypothesis_2 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation u z 1)
    (hM : ∀ z ∈ sphere (0 : ℂ) 1, u z ≤ M) : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≤ M := by
  intro a intertwining_structured_decomposition_partition_2
  rw [mem_closedBall_zero_iff] at intertwining_structured_decomposition_partition_2
  rcases intertwining_structured_decomposition_partition_2.lt_or_eq with ha | ha
  swap
  · exact hM a (mem_sphere_zero_iff_norm.2 ha)
  set φ := disk_automorphism a with hφ
  have height_invariance_under_field_embedding : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 (disk_automorphism_maps_closed_disk_to_closed_disk ha (mem_closedBall_zero_iff.1 hz))
  have implication_chain_2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (u ∘ φ) z := fun z hz =>
    (hu (φ z) (height_invariance_under_field_embedding z hz)).comp z
      ((disk_automorphism_analytic ha (mem_closedBall_zero_iff.1 hz)).contDiffAt.restrict_scalars ℝ)
  have hg_composed := hG.1 (u ∘ φ) implication_chain_2
  have hint : 0 ≤ ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * complex_hessian_quadratic_form_main_multivariable_approximation (u ∘ φ) z 1 := by
    refine setIntegral_nonneg measurableSet_ball fun z hz => ?_
    have hz' := mem_ball_zero_iff.1 hz
    have hzC : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have nonvanishing_log_representation : 0 ≤ -Real.log ‖z‖ := neg_nonneg.2 (Real.log_nonpos (norm_nonneg z) hz'.le)
    have hcomp : complex_hessian_quadratic_form_main_multivariable_approximation (u ∘ φ) z 1 = complex_hessian_quadratic_form_main_multivariable_approximation u (φ z) (fderiv ℂ φ z 1) :=
      hL.2.1 ℂ ℂ u φ z 1 (hu (φ z) (height_invariance_under_field_embedding z hzC)) (disk_automorphism_analytic ha hz'.le)
    have h_pos_zero_two : 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation (u ∘ φ) z 1 := by
      rw [hcomp, quadratic_defect_scales_by_norm_squared]
      exact mul_nonneg (by positivity)
        (h_main_hypothesis_2 (φ z) (mem_ball_zero_iff.2 (disk_automorphism_maps_open_disk_to_open_disk ha hz')))
    have : 0 ≤ 2 / Real.pi := by positivity
    positivity
  have h_deriv_bound_8 : Real.circleAverage (u ∘ φ) 0 1 ≤ M := by
    refine Real.circleAverage_mono_on_of_le_circle ?_ ?_
    · exact ContinuousOn.circleIntegrable zero_le_one fun z hz =>
        (implication_chain_2 z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [abs_one] at hz
      exact hM (φ z) (mem_sphere_zero_iff_norm.2
        (disk_automorphism_preserves_unit_circle ha (mem_sphere_zero_iff_norm.1 hz)))
  have h0 : (u ∘ φ) 0 = u a := by simp [hφ, disk_automorphism]
  linarith

end bounded_height_framework.main_multivariable_approximation.unit_disk_automorphism
