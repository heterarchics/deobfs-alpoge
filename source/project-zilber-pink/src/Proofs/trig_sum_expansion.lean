import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.gamma_log_expression
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zeros_summability_decay
import Proofs.zeta_kernel_integral
import Proofs.lseries_continuity_bounds
import Proofs.riemann_zeta_integrand
import Proofs.resolvent_zeta_integral

namespace invariant_function_structure
namespace Core

open Complex MeasureTheory

theorem sum_formula_with_trig_expansion (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : core_conditions F c m a b Q) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n) =
      (m : ℂ) * (riemann_zeta_partial_integral x 1 + riemann_zeta_partial_integral x 0) - (a : ℂ) * ∑' k : ℕ, riemann_zeta_partial_integral x (-(2 * (k : ℂ))) -
        (b : ℂ) * ∑' k : ℕ, riemann_zeta_partial_integral x (-(2 * (k : ℂ) + 1)) - sum_bound_bounded_arithmetic_instances_2 F (riemann_zeta_partial_integral x) := by
  obtain ⟨hd, hgr, hz, -, hc, nonvanishing_log_representation⟩ := hF
  have hG : growth_bound_exp_one_half_power F := hgr
  have hasFDeriv_re_of_hasDerivAt : ∀ t : ℝ, (2 + (t : ℂ) * I).re = 2 := fun t => by simp
  have has_deriv_at_smul_single : ∀ t : ℝ, LSeries c (2 + t * I) =
      core_log_gamma_expression m a b Q (2 + t * I) - logDeriv F (2 + t * I) := by
    intro t
    rw [nonvanishing_log_representation _ (by rw [hasFDeriv_re_of_hasDerivAt t]; norm_num)]
    ring
  let f_i_nonzero : ℝ → ℂ := fun t => riemann_zeta_partial_integral x (2 + t * I)
  let g_at_base : ℝ → ℂ := fun t => riemann_zeta_partial_integral x (2 + t * I) / (2 + t * I - 0)
  let g1 : ℝ → ℂ := fun t => riemann_zeta_partial_integral x (2 + t * I) / (2 + t * I - 1)
  let h0 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((0 : ℕ) : ℂ)) * riemann_zeta_partial_integral x (2 + t * I)
  let h1 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((1 : ℕ) : ℂ)) * riemann_zeta_partial_integral x (2 + t * I)
  let kappa_injective : ℝ → ℂ := fun t => logDeriv F (2 + t * I) * riemann_zeta_partial_integral x (2 + t * I)
  have i_two_ge_one : Integrable g_at_base := lseries_perron_resolvent.kernel_divided_by_shift_integrable x hx 0 (by norm_num)
  have inv_gamma_mul_eq_one : Integrable g1 := lseries_perron_resolvent.kernel_divided_by_shift_integrable x hx 1 (by norm_num)
  have iterate_three_eq_compose : Integrable f_i_nonzero := lseries_perron_resolvent.mellin_kernel_integrable x hx
  have iterate_four_eq_compose : Integrable h0 := lseries_perron_resolvent.integrable_log_deriv_gamma_times_factor x hx 0 (by norm_num)
  have choice_cubic_bound : Integrable h1 := lseries_perron_resolvent.integrable_log_deriv_gamma_times_factor x hx 1 le_rfl
  have iterate_six_unfold : Integrable kappa_injective := lseries_perron_resolvent.integrability_log_deriv_times_kernel F hd hG hz x hx
  have v1 : ∫ t, g_at_base t = 2 * Real.pi * riemann_zeta_partial_integral x 0 := lseries_perron_resolvent.residue_formula_kernel_integral x hx 0 (by norm_num)
  have v2 : ∫ t, g1 t = 2 * Real.pi * riemann_zeta_partial_integral x 1 := lseries_perron_resolvent.residue_formula_kernel_integral x hx 1 (by norm_num)
  have v3 : ∫ t, f_i_nonzero t = 0 := lseries_perron_resolvent.integral_kernel_vanishes x hx
  have bound_g_by_beta_J : ∫ t, h0 t = -(2 * Real.pi) * ∑' k : ℕ, riemann_zeta_partial_integral x (-(2 * (k : ℂ) + ((0 : ℕ) : ℂ))) :=
    lseries_perron_resolvent.integral_log_deriv_gamma_formula x hx 0 (by norm_num)
  have height_one_spectrum_at_five : ∫ t, h1 t = -(2 * Real.pi) * ∑' k : ℕ, riemann_zeta_partial_integral x (-(2 * (k : ℂ) + ((1 : ℕ) : ℂ))) :=
    lseries_perron_resolvent.integral_log_deriv_gamma_formula x hx 1 le_rfl
  have v6 : ∫ t, kappa_injective t = 2 * Real.pi * sum_bound_bounded_arithmetic_instances_2 F (riemann_zeta_partial_integral x) :=
    lseries_perron_resolvent.integral_log_deriv_formula F hd hG hz x hx
  have e : ∀ t : ℝ, LSeries c (2 + t * I) * riemann_zeta_partial_integral x (2 + t * I) =
      (m : ℂ) * g_at_base t + (m : ℂ) * g1 t + ((Real.log Q : ℂ) / 2) * f_i_nonzero t +
        ((a : ℂ) * h0 t + (b : ℂ) * h1 t) - kappa_injective t := by
    intro t
    simp only [f_i_nonzero, g_at_base, g1, h0, h1, kappa_injective]
    rw [has_deriv_at_smul_single t]
    unfold core_log_gamma_expression
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
    ring
  have hP := lseries_perron_resolvent.Perron_sum_formula c ((a + b : ℕ) : ℝ) hc x hx
  simp_rw [e] at hP
  have delta_x_expansion_sum : Integrable (fun t => (m : ℂ) * g_at_base t) := i_two_ge_one.const_mul _
  have delta_eq_difference : Integrable (fun t => (m : ℂ) * g1 t) := inv_gamma_mul_eq_one.const_mul _
  have h_main_implication : Integrable (fun t => ((Real.log Q : ℂ) / 2) * f_i_nonzero t) := iterate_three_eq_compose.const_mul _
  have commutator_prop_imp : Integrable (fun t => (a : ℂ) * h0 t) := iterate_four_eq_compose.const_mul _
  have h_exponential_bound : Integrable (fun t => (b : ℂ) * h1 t) := choice_cubic_bound.const_mul _
  have h_sum_integrable : Integrable (fun t => (m : ℂ) * g_at_base t + (m : ℂ) * g1 t) := delta_x_expansion_sum.add delta_eq_difference
  have h_integrable_9 : Integrable (fun t => (m : ℂ) * g_at_base t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * f_i_nonzero t) := h_sum_integrable.add h_main_implication
  have h_integrable_linear_comb : Integrable (fun t => (a : ℂ) * h0 t + (b : ℂ) * h1 t) := commutator_prop_imp.add h_exponential_bound
  have h_integrable_sum : Integrable (fun t => (m : ℂ) * g_at_base t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * f_i_nonzero t + ((a : ℂ) * h0 t + (b : ℂ) * h1 t)) := h_integrable_9.add h_integrable_linear_comb
  rw [integral_sub h_integrable_sum iterate_six_unfold, integral_add h_integrable_9 h_integrable_linear_comb, integral_add h_sum_integrable h_main_implication, integral_add delta_x_expansion_sum delta_eq_difference,
    integral_add commutator_prop_imp h_exponential_bound, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, v1, v2, v3, bound_g_by_beta_J, height_one_spectrum_at_five, v6] at hP
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this.ne')
  simp only [Nat.cast_zero, Nat.cast_one, add_zero] at hP
  apply mul_left_cancel₀ hpi
  rw [← hP]
  ring

end Core
end invariant_function_structure
