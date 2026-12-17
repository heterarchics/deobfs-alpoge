module

public import Proofs.smooth_cutoff_kernel

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology Set

theorem integral_exp_neg_mul_Ioi {σ : ℝ} (hσ : 0 < σ) :
    ∫ u in Ioi (0 : ℝ), rexp (-(σ * u)) = 1 / σ := by
  have h := integral_exp_mul_Ioi (neg_neg_of_pos hσ) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at h
  rw [h, neg_div_neg_eq]

theorem exp_integrable_on_positive_reals {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun u : ℝ => rexp (-(σ * u))) (Ioi 0) := by
  simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hσ

theorem max_minus_b_times_density_integral {b : ℝ} (hb : 0 ≤ b) :
    ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (cubic_relu_of_one_minus_exp 0 u * rexp (-u)) =
      4 * rexp (-(1 * b)) / 1 ^ 2 - 12 * rexp (-(2 * b)) / 2 ^ 2 +
        12 * rexp (-(3 * b)) / 3 ^ 2 - 4 * rexp (-(4 * b)) / 4 ^ 2 := by
  have hI : ∀ σ : ℝ, 0 < σ →
      Integrable (fun t => max (t - b) 0 * rexp (-(σ * t))) (volume.restrict (Ioi 0)) :=
    fun σ hσ => integrable_max_times_exp hb hσ
  have hc : ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (cubic_relu_of_one_minus_exp 0 u * rexp (-u)) =
      ∫ u in Ioi (0 : ℝ), (4 * (max (u - b) 0 * rexp (-(1 * u))) -
        12 * (max (u - b) 0 * rexp (-(2 * u))) + 12 * (max (u - b) 0 * rexp (-(3 * u))) -
        4 * (max (u - b) 0 * rexp (-(4 * u)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [expansion_additive_combinatorics_sieve_2 (le_of_lt hu)]
    ring
  rw [hc, integral_sub, integral_add, integral_sub]
  · simp only [integral_const_mul, integral_max_minus_exp_real hb (by norm_num : (0 : ℝ) < 1),
      integral_max_minus_exp_real hb (by norm_num : (0 : ℝ) < 2),
      integral_max_minus_exp_real hb (by norm_num : (0 : ℝ) < 3),
      integral_max_minus_exp_real hb (by norm_num : (0 : ℝ) < 4)]
    ring
  all_goals first
    | exact (hI _ (by norm_num)).const_mul _
    | exact ((hI _ (by norm_num)).const_mul _).sub ((hI _ (by norm_num)).const_mul _)
    | exact (((hI _ (by norm_num)).const_mul _).sub ((hI _ (by norm_num)).const_mul _)).add
        ((hI _ (by norm_num)).const_mul _)

theorem density_integrable_and_normalizes :
    IntegrableOn (fun u => cubic_relu_of_one_minus_exp 0 u * rexp (-u)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), cubic_relu_of_one_minus_exp 0 u * rexp (-u) = 1 := by
  have hE : ∀ σ : ℝ, 0 < σ → Integrable (fun u : ℝ => rexp (-(σ * u))) (volume.restrict (Ioi 0)) :=
    fun σ hσ => exp_integrable_on_positive_reals hσ
  have hsum : Integrable (fun u : ℝ => 4 * rexp (-(1 * u)) - 12 * rexp (-(2 * u)) +
      12 * rexp (-(3 * u)) - 4 * rexp (-(4 * u))) (volume.restrict (Ioi 0)) :=
    ((((hE 1 (by norm_num)).const_mul 4).sub ((hE 2 (by norm_num)).const_mul 12)).add
      ((hE 3 (by norm_num)).const_mul 12)).sub ((hE 4 (by norm_num)).const_mul 4)
  have heq : Set.EqOn (fun u : ℝ => 4 * rexp (-(1 * u)) - 12 * rexp (-(2 * u)) +
      12 * rexp (-(3 * u)) - 4 * rexp (-(4 * u))) (fun u => cubic_relu_of_one_minus_exp 0 u * rexp (-u)) (Ioi 0) :=
    fun u hu => (expansion_additive_combinatorics_sieve_2 (le_of_lt hu)).symm
  refine ⟨IntegrableOn.congr_fun hsum heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_sub, integral_add, integral_sub]
  · simp only [integral_const_mul, integral_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1),
      integral_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2),
      integral_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3),
      integral_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 4)]
    norm_num
  all_goals first
    | exact (hE _ (by norm_num)).const_mul _
    | exact ((hE _ (by norm_num)).const_mul _).sub ((hE _ (by norm_num)).const_mul _)
    | exact (((hE _ (by norm_num)).const_mul _).sub ((hE _ (by norm_num)).const_mul _)).add
        ((hE _ (by norm_num)).const_mul _)

theorem max_minus_b_times_density_integrable (b : ℝ) :
    IntegrableOn (fun u => max (u - b) 0 * (cubic_relu_of_one_minus_exp 0 u * rexp (-u))) (Ioi 0) := by
  have hc := continuous_cubic_relu_exp 0
  refine (((integrable_t_times_exp_neg one_pos).const_mul 4).add
    ((exp_integrable_on_positive_reals one_pos).const_mul (4 * |b|))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨h0, h4⟩ := cubic_relu_exp_bounded_by_four 0 u
  have he := Real.exp_pos (-u)
  have hm : max (u - b) 0 ≤ u + |b| := max_le (by linarith [neg_abs_le b])
    (by linarith [abs_nonneg b, show (0 : ℝ) < u from hu])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (mul_nonneg h0 he.le))]
  simp only [Pi.add_apply, one_mul]
  calc max (u - b) 0 * (cubic_relu_of_one_minus_exp 0 u * rexp (-u)) ≤ (u + |b|) * (4 * rexp (-u)) :=
        mul_le_mul hm (mul_le_mul_of_nonneg_right h4 he.le) (by positivity)
          (by linarith [le_of_lt (show (0 : ℝ) < u from hu), abs_nonneg b])
    _ = 4 * (u * rexp (-u)) + 4 * |b| * rexp (-u) := by ring

theorem as_integral_additive_combinatorics_sieve (b : ℝ) :
    integrated_cutoff_function (rexp (-b)) =
      ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (cubic_relu_of_one_minus_exp 0 u * rexp (-u)) := by
  have e1 : rexp (-(1 * b)) = rexp (-b) ^ 1 := by exact_mod_cast rexp_power_rule 1 b
  have e2 : rexp (-(2 * b)) = rexp (-b) ^ 2 := by exact_mod_cast rexp_power_rule 2 b
  have eval_rename_sum_inr_eq_aeval_map : rexp (-(3 * b)) = rexp (-b) ^ 3 := by exact_mod_cast rexp_power_rule 3 b
  have bounded_rational_projection_from_linear_map : rexp (-(4 * b)) = rexp (-b) ^ 4 := by exact_mod_cast rexp_power_rule 4 b
  rcases le_or_gt 0 b with hb | hb
  · rw [max_minus_b_times_density_integral hb, antiderivative_cubic_on_unit_interval
      (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)), e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map]
    ring
  · obtain ⟨hwi, hw⟩ := density_integrable_and_normalizes
    have h0 := max_minus_b_times_density_integral (le_refl (0 : ℝ))
    have hc : ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (cubic_relu_of_one_minus_exp 0 u * rexp (-u)) =
        ∫ u in Ioi (0 : ℝ), (max (u - 0) 0 * (cubic_relu_of_one_minus_exp 0 u * rexp (-u)) +
          (-b) * (cubic_relu_of_one_minus_exp 0 u * rexp (-u))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu' : (0 : ℝ) < u := hu
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    rw [hc, integral_add (max_minus_b_times_density_integrable 0) (hwi.const_mul _),
      integral_const_mul, hw, h0, antiderivative_log_above_one
      (Real.one_le_exp (by linarith)), Real.log_exp]
    norm_num

end additive_combinatorics_sieve
