import Mathlib
import Proofs.dedekind_zeta_definitions
import Proofs.dedekind_zeta_differentiability

namespace invariant_function_structure

namespace extended_scheme_height_properties

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable (hFE : dedekind_functional_equation) (K : Type) [Field K] [NumberField K]

private lemma complex_gamma_nonzero_dedekind_zeta_analytic {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  have h : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [cpow_def_of_ne_zero h]
  exact exp_ne_zero _

private lemma discriminant_power_nonzero (K : Type) [Field K] [NumberField K] (w : ℂ) :
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ w ≠ 0 := by
  have hc : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero, abs_ne_zero]
    exact_mod_cast discr_ne_zero K
  rw [cpow_def_of_ne_zero hc]
  exact exp_ne_zero _

theorem completed_zeta_equals_shifted_dedekind_zeta {s : ℂ} (hs : 1 < s.re) :
    dedekind_zeta_slope_at_zero hFE K s = (s - 1) * dedekindZeta K s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs
    linarith
  have hpos : 0 < s.re := by linarith
  have g1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
  have g2 : Gammaℂ s ≠ 0 := complex_gamma_nonzero_dedekind_zeta_analytic hpos
  have c1 := discriminant_power_nonzero K (s / 2)
  have h_gamma_pow_ne_zero : Gammaℝ s ^ nrRealPlaces K ≠ 0 := pow_ne_zero _ g1
  have h_bound_7 : Gammaℂ s ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ g2
  rw [second_transform_quotient hFE K hs0, completed_dedekind_zeta, spectrum_fiber_properties.dedekind_zeta_completed_form hFE K hs, inv_pow, inv_pow,
    neg_div, cpow_neg]
  field_simp

theorem completed_zeta_vanishing_equivalence {s : ℂ} (hs : 0 < s.re) :
    completed_dedekind_zeta hFE K s = 0 ↔ spectrum_fiber_properties.dedekind_zeta_function hFE K s = 0 := by
  have g1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have g2 : Gammaℂ s ≠ 0 := complex_gamma_nonzero_dedekind_zeta_analytic hs
  have c1 := discriminant_power_nonzero K (-s / 2)
  rw [completed_dedekind_zeta]
  simp only [mul_eq_zero, pow_eq_zero_iff', inv_eq_zero, g1, g2, c1, false_and, or_false]

end extended_scheme_height_properties

end invariant_function_structure
