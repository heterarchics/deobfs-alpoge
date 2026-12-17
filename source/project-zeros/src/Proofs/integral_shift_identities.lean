module

public import Proofs.cubic_relu_integral

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology Set

theorem integral_shift_identity_additive_combinatorics_sieve {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    ∫ v in Ioi t, derivative_cubic_relu_exp T v * (v + log_transformed_prime_integral v) =
      specific_real_function_via_integral_transform T + 4 * T + ∫ u in Ioi (0 : ℝ), derivative_cubic_relu_exp 0 u * u := by
  have valuation_subring_integral : 0 ≤ T := ht.trans hT
  have hD := continuous_lambert_w
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Set.Ioi_subset_Ioi hT)
    (fun v boolean_component_weight => by simp [derivative_cubic_relu_exp_eq_zero_when_v_le_T (not_lt.1 boolean_component_weight.2)])]
  have hs := integral_shift_Ioi
    (fun u => derivative_cubic_relu_exp T (u + T) * ((u + T) + log_transformed_prime_integral (u + T))) T
  simp only [sub_add_cancel] at hs
  rw [← hs]
  have existence_special_eigenvector : ∀ u ∈ Ioi (0 : ℝ), derivative_cubic_relu_exp T (u + T) * ((u + T) + log_transformed_prime_integral (u + T)) =
      derivative_cubic_relu_exp 0 u * log_transformed_prime_integral (T + u) + T * derivative_cubic_relu_exp 0 u +
        derivative_cubic_relu_exp 0 u * u := by
    intro u _
    rw [derivative_cubic_relu_exp_shift_invariance, add_comm u T]
    ring
  have h_param_power_bound : ∀ u, 0 ≤ u → |log_transformed_prime_integral (T + u)| ≤ T + 1 * u := by
    intro u hu
    have h := lambert_w_abs_bound (T + u)
    have h2 : |T + u| = T + u := abs_of_nonneg (by linarith)
    rw [h2] at h
    linarith
  have i_two_ge_one : IntegrableOn (fun u => derivative_cubic_relu_exp 0 u * log_transformed_prime_integral (T + u)) (Ioi 0) :=
    integrable_on_times_continuous 0 le_rfl (by fun_prop) h_param_power_bound
  have alpha_plus_three_le_two_pow_i_two : IntegrableOn (fun u => derivative_cubic_relu_exp 0 u * 1) (Ioi 0) :=
    integrable_on_times_continuous 0 le_rfl (f := fun _ => (1 : ℝ)) continuous_const
      (A := 1) (B := 0) (fun (u : ℝ) (_ : (0 : ℝ) ≤ u) => by simp)
  have index_type_d_lower_bound_one : IntegrableOn (fun u => derivative_cubic_relu_exp 0 u * u) (Ioi 0) :=
    integrable_on_times_continuous 0 le_rfl (f := fun u => u) continuous_id'
      (A := 0) (B := 1) (fun (u : ℝ) (hu : (0 : ℝ) ≤ u) => by rw [abs_of_nonneg hu]; linarith)
  have h_kernel_nonzero_8 : IntegrableOn (fun u => T * derivative_cubic_relu_exp 0 u) (Ioi 0) := by
    have h := alpha_plus_three_le_two_pow_i_two.const_mul T
    simp only [mul_one] at h
    exact h
  rw [setIntegral_congr_fun measurableSet_Ioi existence_special_eigenvector, integral_add
    (f := fun u => derivative_cubic_relu_exp 0 u * log_transformed_prime_integral (T + u) + T * derivative_cubic_relu_exp 0 u)
    (i_two_ge_one.add h_kernel_nonzero_8) index_type_d_lower_bound_one,
    integral_add i_two_ge_one h_kernel_nonzero_8, integral_const_mul, integral_zero_eq_four]
  have hS : ∫ u in Ioi (0 : ℝ), derivative_cubic_relu_exp 0 u * log_transformed_prime_integral (T + u) =
      specific_real_function_via_integral_transform T := by
    unfold specific_real_function_via_integral_transform exponential_sum_integral_transform
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [sum_representation (le_of_lt hu)]
  rw [hS]
  ring

theorem log_integral_difference_identity {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (Real.log x),
        (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) * chebyshev_theta_sum (rexp v) =
      4 * (Real.log x' - Real.log x) +
        (specific_real_function_via_integral_transform (Real.log x') - specific_real_function_via_integral_transform (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have height_of_finite_family_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_norm_sq_nonneg : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hD := continuous_lambert_w
  have hP := chebyshev_second_continuous
  have c1 := continuous_cubic_relu_exp (Real.log x)
  have c2 := continuous_cubic_relu_exp (Real.log x')
  have hwt := difference_integral_integrable hx hxx hP f_exp_nonneg
    f_exp_le_log4_exp
  set t := Real.log x
  set t' := Real.log x'
  have huv : IntegrableOn (fun v => (cubic_relu_of_one_minus_exp t v - cubic_relu_of_one_minus_exp t' v) *
      (1 + (chebyshev_theta_sum (rexp v) * rexp (-v) - 1))) (Ioi t) := by
    refine IntegrableOn.congr_fun hwt (fun v _ => ?_) measurableSet_Ioi
    simp only [weighted_exponential_kernel]
    ring
  have hb : ∀ v, 0 ≤ v → |v + log_transformed_prime_integral v| ≤ 0 + 2 * v :=
    fun v boolean_component_weight => abs_v_plus_bound boolean_component_weight
  have h1 := integrable_on_times_continuous t height_of_finite_family_nonneg (f := fun v => v + log_transformed_prime_integral v)
    (by fun_prop) hb
  have h2 := integrable_on_times_continuous t' height_of_finite_family_nonneg (f := fun v => v + log_transformed_prime_integral v)
    (by fun_prop) hb
  have hu'v : IntegrableOn (fun v => (derivative_cubic_relu_exp t v - derivative_cubic_relu_exp t' v) *
      (v + log_transformed_prime_integral v)) (Ioi t) := by
    refine (h1.sub h2).congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    ring
  have hcont : Continuous fun v => (cubic_relu_of_one_minus_exp t v - cubic_relu_of_one_minus_exp t' v) * (v + log_transformed_prime_integral v) := by
    fun_prop
  have house_zero_eq_zero_house_function_and_theta_polynomials : Tendsto (fun v => (cubic_relu_of_one_minus_exp t v - cubic_relu_of_one_minus_exp t' v) * (v + log_transformed_prime_integral v))
      (𝓝[>] t) (𝓝 0) := by
    have h := (hcont.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    simpa [cubic_relu_exp_eq_zero_when_v_le_T le_rfl, cubic_relu_exp_eq_zero_when_v_le_T h_norm_sq_nonneg] using h
  have hinf : Tendsto (fun v => (cubic_relu_of_one_minus_exp t v - cubic_relu_of_one_minus_exp t' v) * (v + log_transformed_prime_integral v))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun v : ℝ => 24 * rexp t' * (v ^ 1 * rexp (-v))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (24 * rexp t')
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with v boolean_component_weight
    obtain ⟨n0, n1⟩ := cubic_relu_exp_monotone_difference_bound h_norm_sq_nonneg v
    have hbv := abs_v_plus_bound boolean_component_weight
    have hex : rexp (t' - v) = rexp t' * rexp (-v) := by rw [sub_eq_add_neg, Real.exp_add]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg n0]
    calc (cubic_relu_of_one_minus_exp t v - cubic_relu_of_one_minus_exp t' v) * |v + log_transformed_prime_integral v|
        ≤ (12 * rexp (t' - v)) * (0 + 2 * v) := mul_le_mul n1 hbv (abs_nonneg _) (by positivity)
      _ = 24 * rexp t' * (v ^ 1 * rexp (-v)) := by rw [hex]; ring
  have h_cubic_bound_8 := integral_Ioi_mul_deriv_eq_deriv_mul (a := t) (a' := 0) (b' := 0)
    (u := fun v => cubic_relu_of_one_minus_exp t v - cubic_relu_of_one_minus_exp t' v)
    (u' := fun v => derivative_cubic_relu_exp t v - derivative_cubic_relu_exp t' v)
    (v := fun v => v + log_transformed_prime_integral v)
    (v' := fun v => 1 + (chebyshev_theta_sum (rexp v) * rexp (-v) - 1))
    (fun v _ => (has_deriv_at_cubic_relu_exp t v).sub (has_deriv_at_cubic_relu_exp t' v))
    (fun v _ => (hasDerivAt_id' v).add (has_deriv_at_lambert_w v))
    huv hu'v house_zero_eq_zero_house_function_and_theta_polynomials hinf
  beta_reduce at h_cubic_bound_8
  have hlhs : ∫ v in Ioi t, (weighted_exponential_kernel t v - weighted_exponential_kernel t' v) * chebyshev_theta_sum (rexp v) =
      ∫ v in Ioi t, (cubic_relu_of_one_minus_exp t v - cubic_relu_of_one_minus_exp t' v) *
        (1 + (chebyshev_theta_sum (rexp v) * rexp (-v) - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [weighted_exponential_kernel]
    ring
  have hsplit : ∫ v in Ioi t, (derivative_cubic_relu_exp t v - derivative_cubic_relu_exp t' v) *
      (v + log_transformed_prime_integral v) =
      (∫ v in Ioi t, derivative_cubic_relu_exp t v * (v + log_transformed_prime_integral v)) -
        ∫ v in Ioi t, derivative_cubic_relu_exp t' v * (v + log_transformed_prime_integral v) := by
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hlhs, h_cubic_bound_8, hsplit, integral_shift_identity_additive_combinatorics_sieve height_of_finite_family_nonneg le_rfl,
    integral_shift_identity_additive_combinatorics_sieve height_of_finite_family_nonneg h_norm_sq_nonneg]
  ring

end additive_combinatorics_sieve
