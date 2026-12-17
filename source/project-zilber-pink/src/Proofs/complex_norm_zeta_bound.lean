import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zeta_perron_resolvent

namespace invariant_function_structure
namespace Core
namespace lseries_perron_resolvent

open Complex Filter Topology MeasureTheory

private lemma norm_x_minus_two_eq (x : ℝ) (hx : 2 ≤ x) : ‖(x : ℂ) - 2‖ = x - 2 := by
  rw [show (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by linarith)]

private lemma norm_x_minus_one_eq (x : ℝ) (hx : 2 ≤ x) : ‖(x : ℂ) - 1‖ = x - 1 := by
  rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by linarith)]

private lemma norm_two_pow_s_plus_one (s : ℂ) : ‖(2 : ℂ) ^ (s + 1)‖ = (2 : ℝ) ^ (s.re + 1) := by
  have h := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (s + 1)
  simpa using h

private lemma norm_x_pow_s_plus_one (x : ℝ) (hx : 2 ≤ x) (s : ℂ) :
    ‖(x : ℂ) ^ (s + 1)‖ = x ^ (s.re + 1) := by
  have h := Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < x) (s + 1)
  simpa using h

private lemma triangle_ineq_combined (x : ℝ) (hx : 2 ≤ x) (s : ℂ) :
    ‖((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)‖ ≤
      (x - 2) + (x - 1) * (2 : ℝ) ^ (s.re + 1) + x ^ (s.re + 1) := by
  calc ‖((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)‖
      ≤ ‖((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1)‖ + ‖(x : ℂ) ^ (s + 1)‖ :=
        norm_add_le _ _
    _ ≤ ‖(x : ℂ) - 2‖ + ‖((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1)‖ + ‖(x : ℂ) ^ (s + 1)‖ := by
        gcongr
        exact norm_sub_le _ _
    _ = (x - 2) + (x - 1) * (2 : ℝ) ^ (s.re + 1) + x ^ (s.re + 1) := by
        rw [norm_mul, norm_x_minus_two_eq x hx, norm_x_minus_one_eq x hx, norm_two_pow_s_plus_one,
          norm_x_pow_s_plus_one x hx]

private lemma f_x_s_bound (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ -1) :
    ‖riemann_zeta_partial_integral x s‖ ≤ ((x - 2) + (x - 1) * (2 : ℝ) ^ (s.re + 1) + x ^ (s.re + 1)) /
      ‖s * (s + 1)‖ := by
  rw [zeta_function_closed_form x hx s h₀ h₁, norm_div]
  gcongr
  exact triangle_ineq_combined x hx s

theorem f_x_rho_bound (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖riemann_zeta_partial_integral x ρ‖ ≤ (x ^ (3 / 2 : ℝ) + 4 * x) / ‖ρ * (ρ + 1)‖ := by
  have h₀ : ρ ≠ 0 := by
    rintro rfl
    norm_num at hρ
  have h₁ : ρ ≠ -1 := by
    rintro rfl
    norm_num at hρ
  have e : ρ.re + 1 = 3 / 2 := by rw [hρ]; norm_num
  have h := f_x_s_bound x hx ρ h₀ h₁
  rw [e] at h
  refine h.trans ?_
  gcongr ?_ / _
  have h32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [h32]
  nlinarith [mul_le_mul_of_nonneg_left hs.le (show (0 : ℝ) ≤ x - 1 by linarith)]

private lemma real_pow_three_eq (y : ℝ) : y ^ (3 : ℝ) = y ^ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma numerator_bound_sigma_le_2 (x : ℝ) (hx : 2 ≤ x) (σ : ℝ) (hσ : σ ≤ 2) :
    (x - 2) + (x - 1) * (2 : ℝ) ^ (σ + 1) + x ^ (σ + 1) ≤ x ^ 3 + 9 * x := by
  have h2 : (2 : ℝ) ^ (σ + 1) ≤ 8 := by
    calc (2 : ℝ) ^ (σ + 1) ≤ (2 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 8 := by rw [real_pow_three_eq]; norm_num
  have hxx : x ^ (σ + 1) ≤ x ^ 3 := by
    calc x ^ (σ + 1) ≤ x ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x ^ 3 := real_pow_three_eq x
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ x - 1 by linarith)]

theorem f_x_2_plus_tI_bound (x : ℝ) (hx : 2 ≤ x) (t : ℝ) :
    ‖riemann_zeta_partial_integral x (2 + t * I)‖ ≤ (x ^ 3 + 9 * x) / (1 + t ^ 2) := by
  set s : ℂ := 2 + t * I with h_s_def
  have hasFDeriv_re_of_hasDerivAt : s.re = 2 := by simp [h_s_def]
  have h₀ : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hasFDeriv_re_of_hasDerivAt] at this
    norm_num at this
  have h₁ : s ≠ -1 := by
    intro h
    have := congrArg Complex.re h
    rw [hasFDeriv_re_of_hasDerivAt] at this
    norm_num at this
  have h := f_x_s_bound x hx s h₀ h₁
  have hnum := numerator_bound_sigma_le_2 x hx s.re (by rw [hasFDeriv_re_of_hasDerivAt])
  have hden : 1 + t ^ 2 ≤ ‖s * (s + 1)‖ := by
    have hsq : ‖s * (s + 1)‖ ^ 2 = (4 + t ^ 2) * (9 + t ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_mul, Complex.normSq_apply, Complex.normSq_apply]
      simp [h_s_def]
      ring
    nlinarith [norm_nonneg (s * (s + 1)), sq_nonneg t]
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hx3 : (0 : ℝ) ≤ x ^ 3 + 9 * x := by
    have : (0 : ℝ) ≤ x := by linarith
    positivity
  calc ‖riemann_zeta_partial_integral x s‖ ≤ ((x - 2) + (x - 1) * (2 : ℝ) ^ (s.re + 1) + x ^ (s.re + 1)) /
        ‖s * (s + 1)‖ := h
    _ ≤ (x ^ 3 + 9 * x) / ‖s * (s + 1)‖ := by gcongr ?_ / _
    _ ≤ (x ^ 3 + 9 * x) / (1 + t ^ 2) := by gcongr

theorem f_x_s_general_bound (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (hs : s.re ≤ 2) (h₀ : s ≠ 0)
    (h₁ : s ≠ -1) : ‖riemann_zeta_partial_integral x s‖ ≤ (x ^ 3 + 9 * x) / ‖s * (s + 1)‖ := by
  refine (f_x_s_bound x hx s h₀ h₁).trans ?_
  gcongr ?_ / _
  exact numerator_bound_sigma_le_2 x hx s.re hs

end lseries_perron_resolvent
end Core
end invariant_function_structure
