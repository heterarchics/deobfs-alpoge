module

public import Proofs.chebyshev_theta_deriv
public import Proofs.exp_neg_integral_bounds

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

theorem has_deriv_at_lambert_w (t : ℝ) :
    HasDerivAt log_transformed_prime_integral (chebyshev_theta_sum (exp t) * exp (-t) - 1) t :=
  (continuous_f_exp_times_exp_neg_minus_one.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_lambert_w : Continuous log_transformed_prime_integral :=
  continuous_iff_continuousAt.2 fun t => (has_deriv_at_lambert_w t).continuousAt

theorem lambert_w_abs_bound (t : ℝ) : |log_transformed_prime_integral t| ≤ |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
    (f := fun u : ℝ => chebyshev_theta_sum (exp u) * exp (-u) - 1)
    fun u _ => by rw [Real.norm_eq_abs]; exact f_exp_times_exp_neg_minus_one_bounded u
  simpa [log_transformed_prime_integral, Real.norm_eq_abs] using h

theorem laplace_transform_lambert_w {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (log_transformed_prime_integral t : ℂ) * Complex.exp (-s * t) =
      1 / s * ∫ t in Set.Ioi (0 : ℝ),
        ((chebyshev_theta_sum (exp t) * exp (-t) - 1 : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (log_transformed_prime_integral t : ℂ))
      (((chebyshev_theta_sum (exp x) * exp (-x) - 1 : ℝ) : ℂ)) x :=
    fun x _ => (has_deriv_at_lambert_w x).ofReal_comp
  have boolean_component_weight : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -Complex.exp (-s * t) / s)
      (Complex.exp (-s * x)) x := by
    intro x _
    have h := (((hasDerivAt_id (x : ℂ)).const_mul (-s)).cexp.neg).div_const s
    have h' := h.comp_ofReal
    convert h' using 1
    · funext y
      simp only [Pi.neg_apply, id]
    · simp only [id]
      field_simp
  have h_continuous_on_2 : Continuous fun t : ℝ => (log_transformed_prime_integral t : ℂ) :=
    Complex.continuous_ofReal.comp continuous_lambert_w
  have h_special_derivation : Continuous fun t : ℝ => Complex.exp (-s * t) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have huv : IntegrableOn ((fun t : ℝ => (log_transformed_prime_integral t : ℂ)) *
      fun t : ℝ => Complex.exp (-s * t)) (Set.Ioi 0) := by
    refine Integrable.mono' (integrable_t_times_exp_neg hs) (h_continuous_on_2.mul h_special_derivation).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [Pi.mul_apply, norm_mul, norm_complex_exp_neg, Complex.norm_real, Real.norm_eq_abs]
    have h1 := lambert_w_abs_bound t
    rw [abs_of_pos ht'] at h1
    exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
  have hu'v : IntegrableOn ((fun t : ℝ => ((chebyshev_theta_sum (exp t) * exp (-t) - 1 : ℝ) : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) (Set.Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => rexp (-(s.re * t)) / ‖s‖) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hs).div_const ‖s‖)
        (fun t _ => by simp only [neg_mul]) measurableSet_Ioi
    refine Integrable.mono' hb
      (((Complex.continuous_ofReal.comp continuous_f_exp_times_exp_neg_minus_one).mul
        (h_special_derivation.neg.div_const s))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Pi.mul_apply, norm_mul, norm_div, norm_neg, norm_complex_exp_neg, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 := f_exp_times_exp_neg_minus_one_bounded t
    calc |chebyshev_theta_sum (exp t) * exp (-t) - 1| * (rexp (-(s.re * t)) / ‖s‖)
        ≤ 1 * (rexp (-(s.re * t)) / ‖s‖) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (exp_pos _).le hsn.le)
      _ = rexp (-(s.re * t)) / ‖s‖ := one_mul _
  have h0 : Tendsto ((fun t : ℝ => (log_transformed_prime_integral t : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous ((fun t : ℝ => (log_transformed_prime_integral t : ℂ)) *
        fun t : ℝ => -Complex.exp (-s * t) / s) := h_continuous_on_2.mul (h_special_derivation.neg.div_const s)
    have h := hc.tendsto 0
    simp only [Pi.mul_apply, log_transformed_prime_integral, intervalIntegral.integral_same,
      Complex.ofReal_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto ((fun t : ℝ => (log_transformed_prime_integral t : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) atTop (𝓝 0) := by
    have ha := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s.re hs).div_const ‖s‖
    rw [zero_div] at ha
    refine squeeze_zero_norm' ?_ ha
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Pi.mul_apply, norm_mul, norm_div, norm_neg, norm_complex_exp_neg, Complex.norm_real,
      Real.norm_eq_abs, rpow_one, neg_mul]
    have h1 := lambert_w_abs_bound t
    rw [abs_of_nonneg ht] at h1
    calc |log_transformed_prime_integral t| * (rexp (-(s.re * t)) / ‖s‖) ≤ t * (rexp (-(s.re * t)) / ‖s‖) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (exp_pos _).le hsn.le)
      _ = t * rexp (-(s.re * t)) / ‖s‖ := by ring
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu boolean_component_weight huv hu'v h0 hinf
  rw [h]
  have jacobian_eq : ∀ t : ℝ, ((chebyshev_theta_sum (exp t) * exp (-t) - 1 : ℝ) : ℂ) *
      (-Complex.exp (-s * t) / s) =
      -(1 / s) * (((chebyshev_theta_sum (exp t) * exp (-t) - 1 : ℝ) : ℂ) * Complex.exp (-s * t)) :=
    fun t => by ring
  simp_rw [jacobian_eq]
  rw [integral_const_mul]
  ring

theorem laplace_transform_derivative_expansion {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((chebyshev_theta_sum (exp t) * exp (-t) - 1 : ℝ) : ℂ) *
        Complex.exp (-s * t) =
      (∫ t in Set.Ioi (0 : ℝ), (chebyshev_theta_sum (exp t) : ℂ) * Complex.exp (-(s + 1) * t)) - 1 / s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have existence_special_eigenvector : ∀ t : ℝ, ((chebyshev_theta_sum (exp t) * exp (-t) - 1 : ℝ) : ℂ) * Complex.exp (-s * t) =
      (chebyshev_theta_sum (exp t) : ℂ) * Complex.exp (-(s + 1) * t) - Complex.exp (-s * t) := by
    intro t
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_one]
    rw [show -(s + 1) * (t : ℂ) = -(t : ℂ) + -s * t by ring, Complex.exp_add]
    ring
  have hE : IntegrableOn (fun t : ℝ => Complex.exp (-s * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hs) 0
  have hP : IntegrableOn (fun t : ℝ => (chebyshev_theta_sum (exp t) : ℂ) * Complex.exp (-(s + 1) * t))
      (Set.Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => log 4 * rexp (-(s.re * t))) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hs).const_mul (log 4))
        (fun t _ => by simp only [neg_mul]) measurableSet_Ioi
    refine Integrable.mono' hb ((Complex.continuous_ofReal.comp chebyshev_second_continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [norm_mul, norm_complex_exp_neg, Complex.norm_real,
      Real.norm_of_nonneg (f_exp_nonneg t)]
    have hasFDeriv_re_of_hasDerivAt : (s + 1).re = s.re + 1 := by simp
    rw [hasFDeriv_re_of_hasDerivAt]
    calc chebyshev_theta_sum (exp t) * rexp (-((s.re + 1) * t))
        ≤ log 4 * exp t * rexp (-((s.re + 1) * t)) :=
          mul_le_mul_of_nonneg_right (f_exp_le_log4_exp t) (exp_pos _).le
      _ = log 4 * rexp (-(s.re * t)) := by
          rw [mul_assoc, ← exp_add]
          congr 2
          ring
  simp_rw [existence_special_eigenvector]
  rw [integral_sub hP hE, integral_exp_mul_complex_Ioi (by simpa using hs) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

end additive_combinatorics_sieve
