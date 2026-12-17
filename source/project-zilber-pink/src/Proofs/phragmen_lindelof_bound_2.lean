import Mathlib
import Proofs.diophantine_approximation_3
set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open Metric Filter Topology

theorem phragmen_lindelof_bound_holds_matrix_determinant_diophantine_approximation : phragmen_lindelof_bound_matrix_determinant_diophantine_approximation := by
  intro F s p M hs hp hF hper hM hlim
  classical
  have hUo : IsOpen {z : ℂ | -2 * s < z.im} := isOpen_lt continuous_const Complex.continuous_im
  set G : ℂ → ℂ := fun z => if -2 * s < z.im then F z else 0 with h_zero_2
  have h_periodic_4 : Function.Periodic G (p : ℂ) := by
    intro z
    simp only [h_zero_2, Complex.add_im, Complex.ofReal_im, add_zero]
    split_ifs with h
    · exact hper z h
    · rfl
  have h_option_equiv_eq : ∀ z : ℂ, -2 * s < z.im → G =ᶠ[𝓝 z] F := by
    intro z hz
    filter_upwards [hUo.mem_nhds hz] with w hw
    simp only [h_zero_2, if_pos (show -2 * s < w.im from hw)]
  have h_log_height_bound_11 : ∀ z : ℂ, -2 * s < z.im → DifferentiableAt ℂ G z := by
    intro z hz
    exact (hF.differentiableAt (hUo.mem_nhds hz)).congr_of_eventuallyEq (h_option_equiv_eq z hz)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    Filter.tendsto_comap.eventually (eventually_gt_atTop 0)
  have h_tendsto_5 : Tendsto G (comap Complex.im atTop) (𝓝 0) := by
    refine Tendsto.congr' ?_ hlim
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with z hz
    simp only [h_zero_2, if_pos (show -2 * s < z.im by linarith)]
  have non_splitting_chain : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ G z := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with z hz
    exact h_log_height_bound_11 z (by linarith)
  set Φ := Function.Periodic.cuspFunction p G with hΦ
  have equiv_lift_commute : Φ 0 = 0 := Function.Periodic.cuspFunction_zero_of_zero_at_inf hp h_tendsto_5
  have diff_at_zero : DifferentiableAt ℂ Φ 0 :=
    Function.Periodic.differentiableAt_cuspFunction_zero hp h_periodic_4 non_splitting_chain
      (Filter.ZeroAtFilter.boundedAtFilter h_tendsto_5)
  have hpi : 0 < Real.pi := Real.pi_pos
  set R₀ := Real.exp (4 * Real.pi * s / p) with hR₀
  set R₁ := Real.exp (2 * Real.pi * s / p) with hR₁
  have h_r_pos : 0 < R₁ := Real.exp_pos _
  have h_r_gt_one : 1 < R₁ := Real.one_lt_exp_iff.mpr (by positivity)
  have h_radius_lt : R₁ < R₀ := by
    rw [hR₁, hR₀, Real.exp_lt_exp]
    apply div_lt_div_of_pos_right _ hp
    nlinarith
  have graded_ideal_gen : ∀ q ∈ ball (0 : ℂ) R₀, DifferentiableAt ℂ Φ q := by
    intro q hq
    by_cases zero_character_bounded_denominator : q = 0
    · subst zero_character_bounded_denominator; exact diff_at_zero
    rw [← Function.Periodic.qParam_right_inv hp.ne' zero_character_bounded_denominator]
    apply Function.Periodic.differentiableAt_cuspFunction hp.ne' h_periodic_4
    apply h_log_height_bound_11
    rw [Function.Periodic.im_invQParam]
    have ext_implies_cohomological_dimension_growth_bound : 0 < ‖q‖ := norm_pos_iff.mpr zero_character_bounded_denominator
    have q_ne_zero_x : ‖q‖ < R₀ := by simpa using hq
    have hL : Real.log ‖q‖ < 4 * Real.pi * s / p := by
      rw [Real.log_lt_iff_lt_exp ext_implies_cohomological_dimension_growth_bound]; exact q_ne_zero_x
    have hL' : Real.log ‖q‖ * p < 4 * Real.pi * s := (lt_div_iff₀ hp).mp hL
    have : -p / (2 * Real.pi) * Real.log ‖q‖ = -(Real.log ‖q‖ * p) / (2 * Real.pi) := by ring
    rw [this, lt_div_iff₀ (by positivity)]
    nlinarith
  set g := dslope Φ 0 with hg
  have hgd : DifferentiableOn ℂ g (ball (0 : ℂ) R₀) :=
    (differentiableOn_dslope (ball_mem_nhds 0 (by linarith))).2
      (fun q hq => (graded_ideal_gen q hq).differentiableWithinAt)
  have h_sphere_subset : ∀ q ∈ sphere (0 : ℂ) R₁, ‖g q‖ ≤ M / R₁ := by
    intro q hq
    have ext_implies_cohomological_dimension_growth_bound : ‖q‖ = R₁ := by simpa using hq
    have zero_character_bounded_denominator : q ≠ 0 := by
      intro h; rw [h, norm_zero] at ext_implies_cohomological_dimension_growth_bound; linarith
    rw [hg, dslope_of_ne _ zero_character_bounded_denominator, slope_def_field, equiv_lift_commute, sub_zero, sub_zero, norm_div, ext_implies_cohomological_dimension_growth_bound]
    apply div_le_div_of_nonneg_right _ h_r_pos.le
    rw [hΦ, Function.Periodic.cuspFunction_eq_of_nonzero _ _ zero_character_bounded_denominator]
    have hasFDeriv_im_of_hasDerivAt : (Function.Periodic.invQParam p q).im = -s := by
      rw [Function.Periodic.im_invQParam, ext_implies_cohomological_dimension_growth_bound, hR₁, Real.log_exp]
      field_simp
    simp only [h_zero_2, if_pos (show -2 * s < (Function.Periodic.invQParam p q).im by rw [hasFDeriv_im_of_hasDerivAt]; linarith)]
    exact hM _ hasFDeriv_im_of_hasDerivAt
  have hmax : ‖g 1‖ ≤ M / R₁ := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ h_r_pos.ne']
      exact hgd.mono (closedBall_subset_ball h_radius_lt)
    · intro z hz
      rw [frontier_ball _ h_r_pos.ne'] at hz
      exact h_sphere_subset z hz
    · rw [closure_ball _ h_r_pos.ne']
      simp [h_r_gt_one.le]
  have hg1 : g 1 = F 0 := by
    rw [hg, dslope_of_ne _ one_ne_zero, slope_def_field, equiv_lift_commute, sub_zero, sub_zero, div_one]
    have h1 : Function.Periodic.qParam p 0 = 1 := by simp [Function.Periodic.qParam]
    rw [← h1, hΦ, Function.Periodic.eq_cuspFunction hp.ne' h_periodic_4 0]
    simp only [h_zero_2, Complex.zero_im]
    rw [if_pos (by linarith)]
  rw [← hg1]
  calc ‖g 1‖ ≤ M / R₁ := hmax
    _ = M * Real.exp (-(2 * Real.pi * s / p)) := by rw [Real.exp_neg, div_eq_mul_inv]

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
