import Mathlib
import Proofs.periodic_holomorphic_extension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I.periodic_extension_upper_half_plane

open Metric Filter Function Complex

noncomputable def upper_half_plane_truncation (f : ℂ → ℂ) : ℂ → ℂ := fun u => if 0 < u.im then f u else 0

theorem periodic_extension_period_1 (f : ℂ → ℂ) (hper : ∀ u ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, f (u + 1) = f u) :
    Periodic (upper_half_plane_truncation f) 1 := by
  intro u
  have hasFDeriv_im_of_hasDerivAt : (u + 1).im = u.im := by simp
  unfold upper_half_plane_truncation
  rw [hasFDeriv_im_of_hasDerivAt]
  split_ifs with h
  · exact hper u h
  · rfl

theorem periodic_extension_agrees_on_upper_half_plane (f : ℂ → ℂ) {u : ℂ} (hu : u ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) : upper_half_plane_truncation f u = f u := by
  have h : 0 < u.im := hu
  simp [upper_half_plane_truncation, h]

theorem periodic_extension_differentiable_on_upper_half_plane (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (upper_half_plane_truncation f) u := by
  have hopen : IsOpen abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := isOpen_lt continuous_const Complex.continuous_im
  have hmem : abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical ∈ nhds u := hopen.mem_nhds hu
  have hfu : DifferentiableAt ℂ f u := (hf u hu).differentiableAt hmem
  refine hfu.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with v boolean_component_weight
  exact periodic_extension_agrees_on_upper_half_plane f boolean_component_weight

theorem periodic_extension_bounded_by_K (f : ℂ → ℂ) (K : ℝ) (hper : ∀ u ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, f (u + 1) = f u)
    (hb : ∀ u ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, |u.re| ≤ 1 → ‖f u‖ ≤ K) (u : ℂ) : ‖upper_half_plane_truncation f u‖ ≤ max K 0 := by
  by_cases h : 0 < u.im
  · have hp := periodic_extension_period_1 f hper
    have e1 : upper_half_plane_truncation f (u - (⌊u.re⌋ : ℤ) * 1) = upper_half_plane_truncation f u := hp.sub_int_mul_eq ⌊u.re⌋
    rw [← e1]
    have boolean_component_weight : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im = u.im := by simp
    have fract_re_eq : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).re = Int.fract u.re := by
      show _ = u.re - (⌊u.re⌋ : ℝ)
      simp
    have hmem : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1) ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
      show 0 < (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im
      rw [boolean_component_weight]; exact h
    rw [periodic_extension_agrees_on_upper_half_plane f hmem]
    refine le_trans (hb _ hmem ?_) (le_max_left _ _)
    rw [fract_re_eq, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · simp [upper_half_plane_truncation, h]

end abc_analytic_foundation.I.periodic_extension_upper_half_plane

namespace abc_analytic_foundation.I

open Metric Filter Function Complex abc_analytic_foundation.I.periodic_extension_upper_half_plane

theorem trivial_composition_identity : abc_analytic_foundation.I.trilinear_bound_growth_estimates.periodic_holomorphic_extension_to_ball := by
  intro f K hf hper hb
  have hp := periodic_extension_period_1 f hper
  have hh : (0 : ℝ) < 1 := one_pos
  have im_eventually_pos : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))
  have h_hol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (upper_half_plane_truncation f) z := by
    filter_upwards [im_eventually_pos] with z hz
    exact periodic_extension_differentiable_on_upper_half_plane f hf hz
  have h_bd : Filter.BoundedAtFilter (comap Complex.im atTop) (upper_half_plane_truncation f) := by
    refine Asymptotics.IsBigO.of_bound (max K 0) (Eventually.of_forall fun z => ?_)
    simpa using periodic_extension_bounded_by_K f K hper hb z
  refine ⟨Periodic.cuspFunction 1 (upper_half_plane_truncation f), ?_, ?_⟩
  · intro q hq
    refine DifferentiableAt.differentiableWithinAt ?_
    have integral_valued_implies_bounded_denominator : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    by_cases zero_character_bounded_denominator : q = 0
    · subst zero_character_bounded_denominator
      exact Periodic.differentiableAt_cuspFunction_zero hh hp h_hol h_bd
    · have hasFDeriv_im_of_hasDerivAt : 0 < (Periodic.invQParam 1 q).im := by
        rw [Periodic.im_invQParam]
        have nonvanishing_log_representation : Real.log ‖q‖ < 0 :=
          Real.log_neg (norm_pos_iff.mpr zero_character_bounded_denominator) integral_valued_implies_bounded_denominator
        have hpi := Real.pi_pos
        have : -(1 : ℝ) / (2 * Real.pi) < 0 := by
          apply div_neg_of_neg_of_pos <;> linarith
        nlinarith
      have e := Periodic.qParam_right_inv (h := 1) one_ne_zero zero_character_bounded_denominator
      rw [← e]
      exact Periodic.differentiableAt_cuspFunction one_ne_zero hp (periodic_extension_differentiable_on_upper_half_plane f hf hasFDeriv_im_of_hasDerivAt)
  · intro u hu
    rw [abc_analytic_foundation.q_param_equals_periodic_qparam, Periodic.eq_cuspFunction one_ne_zero hp, periodic_extension_agrees_on_upper_half_plane f hu]

end abc_analytic_foundation.I
