module

public import Proofs.laplace_prime_integral
public import Proofs.log_prime_von_mangoldt

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

open Set

noncomputable def zeta_log_derivative_correction (h R : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w = 1 then R 1 - h 1 else -deriv riemannZeta w / riemannZeta w - 1 / (w - 1) - h w

noncomputable def shifted_zeta_correction (h R : ℂ → ℂ) (s : ℂ) : ℂ :=
  (zeta_log_derivative_correction h R (s + 1) - s - 2) / (s + 1) ^ 2

variable {h R : ℂ → ℂ}

theorem zeta_correction_analytic (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    {w : ℂ} (hw1 : w ≠ 1) (hasFDeriv_re_of_hasDerivAt : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (zeta_log_derivative_correction h R) w := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun z : ℂ => -(deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) - h z)
      =ᶠ[𝓝 w] zeta_log_derivative_correction h R := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw1] with z coordinate_satisfies_H
    have stalk_ideal_is_bot : z ≠ 1 := coordinate_satisfies_H
    simp only [zeta_log_derivative_correction, stalk_ideal_is_bot, ↓reduceIte, neg_div]
  refine AnalyticAt.congr ?_ homogeneous_form_eval_diophantine_approximation_main_2
  have h1 := analytic_log_deriv_zeta_at_nonzero hw1 hz
  have h2 : AnalyticAt ℂ (fun z : ℂ => 1 / (z - 1)) w :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw1)
  exact (h1.neg.sub h2).sub (hh w hasFDeriv_re_of_hasDerivAt)

theorem zeta_correction_analytic_at_one (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w) :
    AnalyticAt ℂ (zeta_log_derivative_correction h R) 1 := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun w : ℂ => R w - h w) =ᶠ[𝓝 1] zeta_log_derivative_correction h R := by
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [hR', self_mem_nhdsWithin] with w hw hw1
      have w_j_eq_val : w ≠ 1 := hw1
      simp only [zeta_log_derivative_correction, w_j_eq_val, ↓reduceIte]
      rw [hw]
      ring
    · simp [zeta_log_derivative_correction]
  exact (hR.sub (hh 1 (by norm_num))).congr homogeneous_form_eval_diophantine_approximation_main_2

theorem zeta_correction_analytic_re_half (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {w : ℂ} (hasFDeriv_re_of_hasDerivAt : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (zeta_log_derivative_correction h R) w := by
  by_cases hw1 : w = 1
  · subst hw1
    exact zeta_correction_analytic_at_one hh hR hR'
  · exact zeta_correction_analytic hh hw1 hasFDeriv_re_of_hasDerivAt hz

theorem prime_sum_equals_correction
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {w : ℂ} (hw : 1 < w.re) :
    ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) = 1 / (w - 1) + zeta_log_derivative_correction h R w := by
  have hw1 : w ≠ 1 := by
    rintro rfl
    norm_num at hw
  simp only [zeta_log_derivative_correction, hw1, ↓reduceIte]
  rw [hsum w hw]
  ring

theorem shifted_correction_analytic (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (hasFDeriv_re_of_hasDerivAt : -1 / 2 < s.re) (hz : riemannZeta (s + 1) ≠ 0) :
    AnalyticAt ℂ (shifted_zeta_correction h R) s := by
  have continuous_dom_restrict : 1 / 2 < (s + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hs1 : (s + 1) ^ 2 ≠ 0 := by
    refine pow_ne_zero _ fun h0 => ?_
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hQ : AnalyticAt ℂ (fun z : ℂ => zeta_log_derivative_correction h R (z + 1)) s :=
    AnalyticAt.comp (g := zeta_log_derivative_correction h R) (f := fun z : ℂ => z + 1) (x := s)
      (zeta_correction_analytic_re_half hh hR hR' continuous_dom_restrict hz) (analyticAt_id.add analyticAt_const)
  exact ((hQ.sub analyticAt_id).sub analyticAt_const).div
    ((analyticAt_id.add analyticAt_const).pow 2) hs1

end additive_combinatorics_sieve
