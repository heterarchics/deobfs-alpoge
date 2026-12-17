import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.gamma_log_expression
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zeros_summability_decay
import Proofs.digamma_gamma_log_bound
import Proofs.resolvent_log_derivative_bound
import Proofs.dirichlet_integral_identity
import Proofs.cauchy_kernel_integral_bound

namespace invariant_function_structure
namespace Core

open Complex

theorem log_deriv_real_part_formula (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : growth_bound_exp_one_half_power F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) :
    ∃ κ : ℝ, ∀ s : ℂ, F s ≠ 0 →
      (logDeriv F s).re = κ + sum_analytic_order_times_real_function F (fun ρ => (s.re - 1 / 2) / ‖s - ρ‖ ^ 2) := by
  exact cauchy_kernel_integral_bounds.log_deriv_real_part_formula F hF hG hz

theorem sum_log_deriv_equals_lseries_real_part {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, core_conditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : functional_equation_symmetry (fun s => ∏ j ∈ S, F j s)) (σ t : ℝ) (hσ : 1 < σ) :
    ∑ j ∈ S, sum_analytic_order_times_real_function (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
      ∑ j ∈ S, (core_log_gamma_expression (m j) (a j) (b j) (Q j) ((σ : ℂ) + (t : ℂ) * I) -
        LSeries (c j) ((σ : ℂ) + (t : ℂ) * I)).re := by
  exact cauchy_kernel_integral_bounds.sum_log_deriv_equals_lseries_real_part S F c m a b Q hF hsym σ t hσ

theorem log_deriv_upper_bound {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, core_conditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : functional_equation_symmetry (fun s => ∏ j ∈ S, F j s)) (t : ℝ) :
    ∑ j ∈ S, sum_analytic_order_times_real_function (F j) (fun ρ => 1 / (1 + (ρ.im - t) ^ 2)) ≤
      ∑ j ∈ S, (Real.log (Q j) + 3 * ((a j + b j + m j : ℕ) : ℝ) * (1 + Real.log (|t| + 2))) := by
  exact cauchy_kernel_integral_bounds.log_deriv_upper_bound S F c m a b Q hF hsym t

end Core
end invariant_function_structure
