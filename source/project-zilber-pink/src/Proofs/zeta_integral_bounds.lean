import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zeta_perron_resolvent
import Proofs.trapezoidal_kernel_integral
import Proofs.complex_norm_zeta_bound
import Proofs.zeta_series_norm_bounds

namespace invariant_function_structure
namespace Core

open Complex

theorem floor_subtraction_formula (x : ℝ) (n : ℕ) (hn : 2 ≤ n) (hnx : (n : ℝ) ≤ x) : piecewise_trapezoidal_bump x n = x - n := by
  exact lseries_perron_resolvent.at_n_equals_x_minus_n x n hn hnx

theorem zeta_integral_explicit_formula (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ -1) :
    riemann_zeta_partial_integral x s = (((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)) /
      (s * (s + 1)) := by
  exact lseries_perron_resolvent.zeta_function_closed_form x hx s h₀ h₁

theorem zeta_integral_at_one (x : ℝ) (hx : 2 ≤ x) : riemann_zeta_partial_integral x 1 = ((x - 1) * (x - 2) / 2 : ℝ) := by
  exact lseries_perron_resolvent.at_one_lseries_perron_resolvent x hx

theorem zeta_integral_at_zero (x : ℝ) (hx : 2 ≤ x) :
    riemann_zeta_partial_integral x 0 = (x * Real.log x - 2 * (x - 1) * Real.log 2 : ℝ) := by
  exact lseries_perron_resolvent.at_zero_lseries_perron_resolvent x hx

theorem zeta_integral_critical_line_bound (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖riemann_zeta_partial_integral x ρ‖ ≤ (x ^ (3 / 2 : ℝ) + 4 * x) / ‖ρ * (ρ + 1)‖ := by
  exact lseries_perron_resolvent.f_x_rho_bound x hx ρ hρ

theorem norm_even_neg_series_bound (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, riemann_zeta_partial_integral x (-(2 * (k : ℂ)))‖ ≤ x * Real.log x + 2 * x := by
  exact lseries_perron_resolvent.norm_sum_even_terms_bound x hx

theorem norm_odd_neg_series_bound (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, riemann_zeta_partial_integral x (-(2 * (k : ℂ) + 1))‖ ≤ 2 * x := by
  exact lseries_perron_resolvent.norm_sum_odd_terms_bound x hx

end Core
end invariant_function_structure
