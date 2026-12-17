import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zeta_perron_resolvent
import Proofs.complex_norm_zeta_bound
import Proofs.zeta_kernel_integral
import Proofs.zeta_series_norm_bounds
import Proofs.real_gamma_log_derivative

namespace invariant_function_structure
namespace Core
namespace lseries_perron_resolvent

open Complex Filter Topology MeasureTheory

private lemma real_pow_three_half_eq_mul_sqrt (a : ℝ) (ha : 0 ≤ a) : a ^ ((3 : ℝ) / 2) = a * √a := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' ha (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

private noncomputable def seq_q_param_toM (r k : ℕ) (t : ℝ) : ℂ :=
  (1 / ((k : ℂ) + 1) - 2 / (2 * (k : ℂ) + (2 + t * I + r))) / 2

private noncomputable def param_power (x : ℝ) (r k : ℕ) (t : ℝ) : ℂ :=
  seq_q_param_toM r k t * riemann_zeta_partial_integral x (2 + t * I)

private noncomputable def majorant_bound_xkt (x : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (x ^ 3 + 9 * x) * ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * (√(1 + |t|) / (1 + t ^ 2)))

private lemma norm_coefficient_bound_lseries_perron_resolvent (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖seq_q_param_toM r k t‖ ≤ (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|) := by
  set z : ℂ := 2 * (k : ℂ) + (2 + t * I + r) with hz
  have hasFDeriv_re_of_hasDerivAt : z.re = 2 * (k : ℝ) + 2 + r := by simp [hz]; ring
  have hasFDeriv_im_of_hasDerivAt : z.im = t := by simp [hz]
  have h_ker_finrank_eq : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_r_le_r_prime : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have norm_nonneg_z : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hasFDeriv_re_of_hasDerivAt] at this
    simp at this
    linarith
  have transition_matrix_existence : (k : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have heq : seq_q_param_toM r k t = ((r : ℂ) + t * I) / (2 * ((k : ℂ) + 1) * z) := by
    unfold seq_q_param_toM
    rw [← hz]
    field_simp
    rw [hz]
    ring
  have hnk : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hnum : ‖(r : ℂ) + t * I‖ ≤ 1 + |t| := by
    calc ‖(r : ℂ) + t * I‖ ≤ ‖(r : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = r + |t| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast]
      _ ≤ 1 + |t| := by linarith
  have hn2 : ‖z‖ ^ 2 = (2 * (k : ℝ) + 2 + r) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt]; ring
  rw [heq, norm_div, norm_mul, norm_mul, hnk, Complex.norm_two,
    real_pow_three_half_eq_mul_sqrt _ (by positivity)]
  set a : ℝ := (k : ℝ) + 1 with ha
  set u : ℝ := |t| with hu
  have imaginary_part_inequality : 1 ≤ a := by rw [ha]; linarith
  have hu0 : 0 ≤ u := abs_nonneg t
  have height_of_pair_u_one : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  set p : ℝ := √(1 + u) with hp
  set q : ℝ := √a with hq
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have norm_inv_two_rat_le_one : q ^ 2 = a := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have zero_character_bounded_denominator : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have quadratic_form_real_part_nonnegativity : 0 < ‖z‖ := norm_pos_iff.mpr norm_nonneg_z
  have hnorm : 0 ≤ ‖(r : ℂ) + t * I‖ := norm_nonneg _
  have hpq : p * q ≤ 2 * ‖z‖ := by
    have h1 : (p * q) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
      rw [mul_pow, mul_pow, hp2, norm_inv_two_rat_le_one, hn2, height_of_pair_u_one]
      nlinarith [sq_nonneg (u - a)]
    nlinarith [mul_pos hp0 zero_character_bounded_denominator]
  rw [div_le_iff₀ (by positivity)]
  calc ‖(r : ℂ) + t * I‖ ≤ p ^ 2 := by rw [hp2]; exact hnum
    _ ≤ (a * q)⁻¹ * p * (2 * a * ‖z‖) := by
      rw [show (a * q)⁻¹ * p * (2 * a * ‖z‖) = p * (2 * ‖z‖) / q by field_simp]
      rw [le_div_iff₀ zero_character_bounded_denominator]
      nlinarith [mul_le_mul_of_nonneg_left hpq hp0.le]

private lemma integrable_sqrt_over_one_plus_sq : Integrable (fun t : ℝ => √(1 + |t|) / (1 + t ^ 2)) := by
  refine Integrable.mono' (g := fun t : ℝ => 2 * (1 + ‖t‖) ^ (-((3 : ℝ) / 2)))
    ((integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)).const_mul 2)
    ((Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)).aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs t, Real.rpow_neg (by positivity), real_pow_three_half_eq_mul_sqrt _ (by positivity),
    Real.norm_of_nonneg (by positivity)]
  set u : ℝ := |t| with hu
  have hu0 : 0 ≤ u := abs_nonneg t
  have height_of_pair_u_one : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  rw [height_of_pair_u_one]
  set p : ℝ := √(1 + u) with hp
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (u - 1)]

private lemma integrand_partial_fraction_decomposition (x : ℝ) (r k : ℕ) (t : ℝ) :
    param_power x r k t = (1 / (2 * ((k : ℂ) + 1))) * riemann_zeta_partial_integral x (2 + t * I) -
      riemann_zeta_partial_integral x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := by
  have h1 : (2 : ℂ) + t * I - (-(2 * (k : ℂ) + r)) = 2 * (k : ℂ) + (2 + t * I + r) := by ring
  rw [h1, show (1 : ℂ) / (2 * ((k : ℂ) + 1)) = 1 / ((k : ℂ) + 1) / 2 by rw [div_div, mul_comm]]
  unfold param_power seq_q_param_toM
  ring

private lemma negative_pole_real_part_bound (r k : ℕ) : (-(2 * (k : ℂ) + r)).re < 2 := by
  have h_ker_finrank_eq : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_r_le_r_prime : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  simp
  linarith

private lemma integrand_integrable_for_x_ge_two (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) : Integrable (param_power x r k) := by
  have : param_power x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * riemann_zeta_partial_integral x (2 + t * I) -
      riemann_zeta_partial_integral x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (integrand_partial_fraction_decomposition x r k)
  rw [this]
  exact ((mellin_kernel_integrable x hx).const_mul _).sub
    (kernel_divided_by_shift_integrable x hx _ (negative_pole_real_part_bound r k))

private lemma integral_evaluation_via_residue (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) :
    ∫ t, param_power x r k t = -(2 * Real.pi) * riemann_zeta_partial_integral x (-(2 * (k : ℂ) + r)) := by
  have : param_power x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * riemann_zeta_partial_integral x (2 + t * I) -
      riemann_zeta_partial_integral x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (integrand_partial_fraction_decomposition x r k)
  rw [this, integral_sub ((mellin_kernel_integrable x hx).const_mul _)
    (kernel_divided_by_shift_integrable x hx _ (negative_pole_real_part_bound r k)), integral_const_mul,
    integral_kernel_vanishes x hx, residue_formula_kernel_integral x hx _ (negative_pole_real_part_bound r k)]
  ring

private lemma integrand_norm_bounded_by_majorant (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖param_power x r k t‖ ≤ majorant_bound_xkt x k t := by
  unfold param_power majorant_bound_xkt
  calc ‖seq_q_param_toM r k t * riemann_zeta_partial_integral x (2 + t * I)‖ = ‖seq_q_param_toM r k t‖ * ‖riemann_zeta_partial_integral x (2 + t * I)‖ := norm_mul _ _
    _ ≤ ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|)) * ((x ^ 3 + 9 * x) / (1 + t ^ 2)) :=
      mul_le_mul (norm_coefficient_bound_lseries_perron_resolvent r hr k t) (f_x_2_plus_tI_bound x hx t) (norm_nonneg _)
        (by positivity)
    _ = _ := by ring

private lemma summable_pow_three_half_inverse :
    Summable (fun k : ℕ => (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma summable_majorant_in_k (x : ℝ) (t : ℝ) : Summable (fun k => majorant_bound_xkt x k t) := by
  unfold majorant_bound_xkt
  exact (summable_pow_three_half_inverse.mul_right _).mul_left _

private lemma integrable_series_sum (x : ℝ) : Integrable (fun t => ∑' k, majorant_bound_xkt x k t) := by
  have : (fun t => ∑' k, majorant_bound_xkt x k t) = fun t => ((x ^ 3 + 9 * x) *
      ∑' k : ℕ, (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) * (√(1 + |t|) / (1 + t ^ 2)) := by
    funext t
    unfold majorant_bound_xkt
    rw [tsum_mul_left, tsum_mul_right]
    ring
  rw [this]
  exact integrable_sqrt_over_one_plus_sq.const_mul _

private lemma has_sum_log_deriv_gamma_series (x : ℝ) (r : ℕ) (t : ℝ) :
    HasSum (fun k => param_power x r k t) ((logDeriv Gammaℝ (2 + t * I + r) + (Real.log Real.pi : ℂ) / 2 +
      (Real.eulerMascheroniConstant : ℂ) / 2) * riemann_zeta_partial_integral x (2 + t * I)) := by
  have hasFDeriv_re_of_hasDerivAt : 0 < (2 + t * I + (r : ℂ)).re := by
    have h_r_le_r_prime : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    simp
    linarith
  exact (gamma_log_derivative.real_gamma_log_series_expansion _ hasFDeriv_re_of_hasDerivAt).mul_right _

private lemma product_decomposition_with_phase (x : ℝ) (r : ℕ) (t : ℝ) :
    logDeriv Gammaℝ (2 + t * I + r) * riemann_zeta_partial_integral x (2 + t * I) = ∑' k, param_power x r k t -
      ((Real.log Real.pi : ℂ) / 2 + (Real.eulerMascheroniConstant : ℂ) / 2) * riemann_zeta_partial_integral x (2 + t * I) := by
  rw [(has_sum_log_deriv_gamma_series x r t).tsum_eq]
  ring

private lemma integrable_bounded_r_series (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t => ∑' k, param_power x r k t) := by
  refine Integrable.mono' (integrable_series_sum x) ?_ (ae_of_all _ fun t => ?_)
  · exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n t => ∑ k ∈ Finset.range n, param_power x r k t)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (integrand_integrable_for_x_ge_two x hx r k).1)
      (ae_of_all _ fun t => (has_sum_log_deriv_gamma_series x r t).summable.hasSum.tendsto_sum_nat)
  · have hs : Summable (fun k => ‖param_power x r k t‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => integrand_norm_bounded_by_majorant x hx r hr k t)
        (summable_majorant_in_k x t)
    exact (norm_tsum_le_tsum_norm hs).trans
      (Summable.tsum_le_tsum (fun k => integrand_norm_bounded_by_majorant x hx r hr k t) hs (summable_majorant_in_k x t))

theorem integrable_log_deriv_gamma_times_factor (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t : ℝ => logDeriv Gammaℝ (2 + t * I + r) * riemann_zeta_partial_integral x (2 + t * I)) := by
  simp_rw [product_decomposition_with_phase x r]
  exact (integrable_bounded_r_series x hx r hr).sub ((mellin_kernel_integrable x hx).const_mul _)

theorem integral_log_deriv_gamma_formula (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    ∫ t : ℝ, logDeriv Gammaℝ (2 + t * I + r) * riemann_zeta_partial_integral x (2 + t * I) =
      -(2 * Real.pi) * ∑' k : ℕ, riemann_zeta_partial_integral x (-(2 * (k : ℂ) + r)) := by
  simp_rw [product_decomposition_with_phase x r]
  rw [integral_sub (integrable_bounded_r_series x hx r hr) ((mellin_kernel_integrable x hx).const_mul _),
    integral_const_mul, integral_kernel_vanishes x hx, mul_zero, sub_zero]
  have h := hasSum_integral_of_dominated_convergence (μ := volume) (fun k t => majorant_bound_xkt x k t)
    (fun k => (integrand_integrable_for_x_ge_two x hx r k).1)
    (fun k => ae_of_all _ fun t => integrand_norm_bounded_by_majorant x hx r hr k t)
    (ae_of_all _ fun t => summable_majorant_in_k x t) (integrable_series_sum x)
    (ae_of_all _ fun t => (has_sum_log_deriv_gamma_series x r t).summable.hasSum)
  simp_rw [integral_evaluation_via_residue x hx r] at h
  exact h.unique (((summable_norm_even_complex_terms x hx r hr).of_norm).hasSum.mul_left _)

end lseries_perron_resolvent
end Core
end invariant_function_structure
