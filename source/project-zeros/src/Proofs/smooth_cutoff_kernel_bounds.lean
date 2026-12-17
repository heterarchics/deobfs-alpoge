module
public import Proofs.smooth_cutoff_prime_sum

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Set

private theorem piecewise_fn_cubic_on_unit_interval {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    smooth_cutoff_kernel y = 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : max (1 - y) 0 = 1 - y := max_eq_left (by linarith)
  rw [smooth_cutoff_kernel, h, div_eq_iff hy.ne']
  ring

private theorem piecewise_fn_reciprocal_above_one {y : ℝ} (hy : 1 ≤ y) : smooth_cutoff_kernel y = 1 / y := by
  have h : max (1 - y) 0 = 0 := max_eq_right (by linarith)
  rw [smooth_cutoff_kernel, h]
  norm_num

theorem cubic_lower_bound_unit_interval {y : ℝ} (hy1 : y ≤ 1) : 1 ≤ 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : 0 ≤ (1 - y) * (3 - 3 * y + y ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (y - 3 / 2)])
  nlinarith [h]

theorem piecewise_fn_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ smooth_cutoff_kernel y := by
  rcases le_total y 1 with h | h
  · rw [piecewise_fn_cubic_on_unit_interval hy h]
    linarith [cubic_lower_bound_unit_interval h]
  · rw [piecewise_fn_reciprocal_above_one h]
    positivity

theorem f_bounded_by_four {y : ℝ} (hy : 0 < y) : smooth_cutoff_kernel y ≤ 4 := by
  rcases le_total y 1 with h | h
  · rw [piecewise_fn_cubic_on_unit_interval hy h]
    have : 0 ≤ y * (6 - 4 * y + y ^ 2) := mul_nonneg hy.le (by nlinarith [sq_nonneg (y - 2)])
    nlinarith [this]
  · rw [piecewise_fn_reciprocal_above_one h, div_le_iff₀ (by linarith)]
    linarith

theorem piecewise_fn_lower_bound_linear {y : ℝ} (hy : 0 < y) : 4 - 6 * y ≤ smooth_cutoff_kernel y := by
  rcases le_total y 1 with h | h
  · rw [piecewise_fn_cubic_on_unit_interval hy h]
    nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ 4 - y)]
  · rw [piecewise_fn_reciprocal_above_one h]
    have : (0 : ℝ) ≤ 1 / y := by positivity
    linarith

theorem piecewise_fn_nonneg_incl_zero {y : ℝ} (hy : 0 ≤ y) : 0 ≤ smooth_cutoff_kernel y := by
  rcases hy.lt_or_eq with h | h
  · exact piecewise_fn_nonneg h
  · subst h
    simp [smooth_cutoff_kernel]

theorem piecewise_fn_upper_bound_four_incl_zero {y : ℝ} (hy : 0 ≤ y) : smooth_cutoff_kernel y ≤ 4 := by
  rcases hy.lt_or_eq with h | h
  · exact f_bounded_by_four h
  · subst h
    simp [smooth_cutoff_kernel]

theorem smooth_cutoff_kernel_measurable_additive_combinatorics_sieve_3 : Measurable smooth_cutoff_kernel := by
  show Measurable fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

theorem piecewise_fn_interval_integrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable smooth_cutoff_kernel volume a b := by
  refine (intervalIntegrable_const (c := (4 : ℝ))).mono_fun' smooth_cutoff_kernel_measurable_additive_combinatorics_sieve_3.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
  have hx0 : 0 ≤ x := le_trans (le_min ha hb) hx.1.le
  show ‖smooth_cutoff_kernel x‖ ≤ 4
  rw [Real.norm_eq_abs, abs_of_nonneg (piecewise_fn_nonneg_incl_zero hx0)]
  exact piecewise_fn_upper_bound_four_incl_zero hx0

private theorem antiderivative_cubic_on_unit_interval {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    integrated_cutoff_function y = 4 * y - 3 * y ^ 2 + 4 / 3 * y ^ 3 - y ^ 4 / 4 := by
  have hc : ∫ u in (0 : ℝ)..y, smooth_cutoff_kernel u = ∫ u in (0 : ℝ)..y, (4 - 6 * u + 4 * u ^ 2 - u ^ 3) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le hy] at hu
    exact piecewise_fn_cubic_on_unit_interval hu.1 (hu.2.trans hy1)
  rw [integrated_cutoff_function, hc]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) y, HasDerivAt (fun v : ℝ => 4 * v - 3 * v ^ 2 + 4 / 3 * v ^ 3 - v ^ 4 / 4)
      (4 - 6 * u + 4 * u ^ 2 - u ^ 3) u := by
    intro u _
    have h := ((((hasDerivAt_id u).const_mul 4).sub ((hasDerivAt_pow 2 u).const_mul 3)).add
      ((hasDerivAt_pow 3 u).const_mul (4 / 3))).sub ((hasDerivAt_pow 4 u).div_const 4)
    exact h.congr_deriv (by norm_num <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

private theorem antiderivative_log_above_one {y : ℝ} (hy : 1 ≤ y) :
    integrated_cutoff_function y = 25 / 12 + log y := by
  have height_zero_one_bound_2 := piecewise_fn_interval_integrable (le_refl (0 : ℝ)) zero_le_one
  have one_sub_y_ne_zero := piecewise_fn_interval_integrable zero_le_one (by linarith : (0 : ℝ) ≤ y)
  rw [integrated_cutoff_function, ← intervalIntegral.integral_add_adjacent_intervals height_zero_one_bound_2 one_sub_y_ne_zero]
  have e1 : ∫ u in (0 : ℝ)..1, smooth_cutoff_kernel u = 25 / 12 := by
    have h := antiderivative_cubic_on_unit_interval (y := 1) zero_le_one le_rfl
    rw [integrated_cutoff_function] at h
    rw [h]
    norm_num
  have q_exists : Set.EqOn smooth_cutoff_kernel (fun u => 1 / u) (Set.uIcc 1 y) := fun u hu => by
    rw [Set.uIcc_of_le hy] at hu
    exact piecewise_fn_reciprocal_above_one hu.1
  rw [e1, intervalIntegral.integral_congr q_exists, integral_one_div_of_pos zero_lt_one (by linarith), div_one]

theorem antiderivative_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ integrated_cutoff_function y :=
  intervalIntegral.integral_nonneg hy fun u hu => piecewise_fn_nonneg_incl_zero hu.1

theorem antiderivative_upper_bound_linear {y : ℝ} (hy : 0 ≤ y) : integrated_cutoff_function y ≤ 4 * y := by
  have h := intervalIntegral.integral_mono_on hy (piecewise_fn_interval_integrable le_rfl hy)
    (intervalIntegrable_const (c := (4 : ℝ))) fun u hu => piecewise_fn_upper_bound_four_incl_zero hu.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [integrated_cutoff_function]
  linarith

theorem integrated_cutoff_bounded_by_log_plus_four {y : ℝ} (hy : 0 < y) : integrated_cutoff_function y ≤ 4 + max (log y) 0 := by
  rcases le_total y 1 with h | h
  · rw [antiderivative_cubic_on_unit_interval hy.le h]
    have : 0 ≤ y ^ 2 * (3 - 4 / 3 * y + y ^ 2 / 4) := mul_nonneg (sq_nonneg y) (by nlinarith)
    nlinarith [le_max_right (log y) 0, this]
  · rw [antiderivative_log_above_one h]
    linarith [le_max_left (log y) 0]

theorem integrated_cutoff_has_derivative {y : ℝ} (hy : 0 < y) :
    HasDerivAt integrated_cutoff_function (smooth_cutoff_kernel y) y := by
  have hc : ContinuousAt smooth_cutoff_kernel y := by
    show ContinuousAt (fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y) y
    exact ((continuous_const.sub (((continuous_const.sub continuous_id).max continuous_const).pow 4))).continuousAt.div
      continuousAt_id hy.ne'
  exact intervalIntegral.integral_hasDerivAt_right (piecewise_fn_interval_integrable le_rfl hy.le)
    smooth_cutoff_kernel_measurable_additive_combinatorics_sieve_3.aestronglyMeasurable.stronglyMeasurableAtFilter hc

theorem f_over_y_lipschitz_in_log {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    |integrated_cutoff_function y₁ / y₁ - integrated_cutoff_function y₀ / y₀| ≤ 8 * |log (y₁ / y₀)| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => integrated_cutoff_function (exp s) * exp (-s))
      (smooth_cutoff_kernel (exp t) - integrated_cutoff_function (exp t) * exp (-t)) t := by
    intro t
    have h1 := (integrated_cutoff_has_derivative (exp_pos t)).comp t (hasDerivAt_exp t)
    have h2 := (hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have d : smooth_cutoff_kernel (exp t) * exp t * exp (-t) + integrated_cutoff_function (exp t) * (exp (-t) * -1) =
        smooth_cutoff_kernel (exp t) - integrated_cutoff_function (exp t) * exp (-t) := by
      linear_combination smooth_cutoff_kernel (exp t) * e
    exact (h1.mul h2).congr_deriv d
  have hb : ∀ t : ℝ, ‖smooth_cutoff_kernel (exp t) - integrated_cutoff_function (exp t) * exp (-t)‖ ≤ 4 := by
    intro t
    have g_at_base := piecewise_fn_nonneg (exp_pos t)
    have analytic_zeta_polynomial_dependence_result := f_bounded_by_four (exp_pos t)
    have drop_first_var_aeval : 0 ≤ integrated_cutoff_function (exp t) * exp (-t) :=
      mul_nonneg (antiderivative_nonneg (exp_pos t).le) (exp_pos _).le
    have pair_four_eq_neg_2 : integrated_cutoff_function (exp t) * exp (-t) ≤ 4 := by
      have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
      calc integrated_cutoff_function (exp t) * exp (-t) ≤ 4 * exp t * exp (-t) :=
            mul_le_mul_of_nonneg_right (antiderivative_upper_bound_linear (exp_pos t).le) (exp_pos _).le
        _ = 4 := by rw [mul_assoc, e, mul_one]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have key := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (Set.mem_univ (log y₀)) (Set.mem_univ (log y₁))
  simp only [exp_neg, exp_log hy₀, exp_log hy₁, Real.norm_eq_abs] at key
  rw [log_div hy₁.ne' hy₀.ne', div_eq_mul_inv, div_eq_mul_inv]
  linarith [abs_nonneg (log y₁ - log y₀)]

end additive_combinatorics_sieve
