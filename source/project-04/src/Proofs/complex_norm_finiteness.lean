import Proofs.subharmonic_viscosity

noncomputable section

open MeasureTheory Metric Set

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.dimension_and_integral_finiteness

open bounded_height_framework.main_multivariable_approximation

private theorem norm_sq_le_quadratic_form_cone_bound_implication_chain {n : ℕ} (y : complex_vector_main_multivariable_approximation n) : ‖y‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation y := by
  have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation y := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hle : ‖y‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = squared_norm_sum_main_multivariable_approximation y := Real.sq_sqrt h0

private theorem finrank_of (n : ℕ) : Module.finrank ℝ (complex_vector_main_multivariable_approximation n) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

theorem integral_neg_power_finite {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs : s < n) :
    ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation y ^ (-s)) < ⊤ := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hs; linarith
    · exact h
  have hd : 1 ≤ Module.finrank ℝ (complex_vector_main_multivariable_approximation n) := by rw [finrank_of]; omega
  have hα : 2 * s < (Module.finrank ℝ (complex_vector_main_multivariable_approximation n) : ℝ) := by
    rw [finrank_of]; push_cast; linarith
  have hcont : Continuous fun y : complex_vector_main_multivariable_approximation n => squared_norm_sum_main_multivariable_approximation y := by
    unfold squared_norm_sum_main_multivariable_approximation; fun_prop
  have hmeas : AEStronglyMeasurable (fun y : complex_vector_main_multivariable_approximation n => squared_norm_sum_main_multivariable_approximation y ^ (-s)) volume :=
    (hcont.measurable.pow_const (-s)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict (ball (0 : complex_vector_main_multivariable_approximation n) 1)),
      ‖squared_norm_sum_main_multivariable_approximation x ^ (-s)‖ ≤ 1 * ‖x‖ ^ (-(2 * s)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation x := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _), one_mul]
    rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
    · have hx0 : x = 0 := norm_eq_zero.1 hx.symm
      subst hx0
      have : squared_norm_sum_main_multivariable_approximation (0 : complex_vector_main_multivariable_approximation n) = 0 := by simp [squared_norm_sum_main_multivariable_approximation]
      rw [this, norm_zero]
      rcases eq_or_lt_of_le hs0 with h | h
      · subst h; simp
      · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    · have h2 : ‖x‖ ^ (-(2 * s)) = (‖x‖ ^ 2) ^ (-s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      rw [h2]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (norm_sq_le_quadratic_form_cone_bound_implication_chain x) (by linarith)
  have hint : IntegrableOn (fun y : complex_vector_main_multivariable_approximation n => squared_norm_sum_main_multivariable_approximation y ^ (-s)) (ball 0 1) volume :=
    integrableOn_ball_of_norm_le_rpow hd hα hbound hmeas
  exact hint.lintegral_lt_top

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.dimension_and_integral_finiteness
