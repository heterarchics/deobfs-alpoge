module

public import Proofs.laplace_transform_vanishing
public import Proofs.laplace_integrability
public import Proofs.zeta_laplace_transform

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem analytic_at_of_log_zeta_remainder (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (hs : 0 ≤ s.re) : AnalyticAt ℂ (shifted_zeta_correction h R) s :=
  shifted_correction_analytic hh hR hR' (by linarith)
    (riemannZeta_ne_zero_of_one_le_re (by simp only [Complex.add_re, Complex.one_re]; linarith))

theorem real_valued_at_zero (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    ((shifted_zeta_correction h R 0).re : ℂ) = shifted_zeta_correction h R 0 :=
  Complex.ext (by simp) (by simp [prime_sum_imaginary_part_at_zero hh hR hR' hsum])

theorem dslope_integral_formula (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {L : NNReal} (hL : LipschitzOnWith L log_transformed_prime_integral (Ici 0)) {s : ℂ} (hs : 0 < s.re) :
    dslope (shifted_zeta_correction h R) 0 s = ∫ t in Ioi (0 : ℝ),
      ((log_transformed_prime_integral t - (shifted_zeta_correction h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hi1 := lipschitz_laplace_integrable_additive_combinatorics_sieve_2 hL hs
  have norm_inv_two_i_complex_le_one : IntegrableOn (fun t : ℝ => (((shifted_zeta_correction h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _
  have h_sum_elim_eq : (fun t : ℝ => ((log_transformed_prime_integral t - (shifted_zeta_correction h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) = fun t : ℝ => (log_transformed_prime_integral t : ℂ) * Complex.exp (-s * t) -
      (((shifted_zeta_correction h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
    funext t
    push_cast
    ring
  rw [h_sum_elim_eq, integral_sub hi1 norm_inv_two_i_complex_le_one, integral_const_mul, laplace_transform_riemann_zeta hsum hs,
    laplace_transform_of_exponential hs, real_valued_at_zero hh hR hR' hsum,
    dslope_of_ne _ hs0, slope_def_module, smul_eq_mul]
  field_simp
  ring

theorem tendsto_to_real_part (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    Tendsto log_transformed_prime_integral atTop (𝓝 (shifted_zeta_correction h R 0).re) := by
  obtain ⟨L, hL⟩ := lipschitz_on_nonneg_reals
  have hG : LipschitzOnWith L (fun t => log_transformed_prime_integral t - (shifted_zeta_correction h R 0).re)
      (Ici 0) := by
    intro x hx y hy
    simpa [edist_sub_right] using hL hx hy
  have hF : ContinuousOn (dslope (shifted_zeta_correction h R) 0) {s : ℂ | 0 ≤ s.re} := fun s hs =>
    (dslope_analytic_at (analytic_at_of_log_zeta_remainder hh hR hR' (by simp))
      (analytic_at_of_log_zeta_remainder hh hR hR' hs)).continuousAt.continuousWithinAt
  have ht := laplace_transform_vanishing hG hF
    (fun s hs => dslope_integral_formula hh hR hR' hsum hL hs)
  simpa using ht.add_const (shifted_zeta_correction h R 0).re

end additive_combinatorics_sieve
