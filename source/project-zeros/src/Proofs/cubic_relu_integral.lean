module

public import Proofs.log_sum_integral_bounds
public import Proofs.lambert_w_transform

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology Set

theorem explicit_formula_additive_combinatorics_sieve {u : ℝ} (hu : 0 ≤ u) :
    derivative_cubic_relu_exp 0 u = 12 * rexp (-(1 * u)) - 24 * rexp (-(2 * u)) + 12 * rexp (-(3 * u)) := by
  have h1 : 0 ≤ 1 - rexp (-u) := by
    have := Real.exp_le_one_iff.2 (by linarith : -u ≤ 0)
    linarith
  have e1 : rexp (-(1 * u)) = rexp (-u) ^ 1 := by exact_mod_cast rexp_power_rule 1 u
  have e2 : rexp (-(2 * u)) = rexp (-u) ^ 2 := by exact_mod_cast rexp_power_rule 2 u
  have eval_rename_sum_inr_eq_aeval_map : rexp (-(3 * u)) = rexp (-u) ^ 3 := by exact_mod_cast rexp_power_rule 3 u
  simp only [derivative_cubic_relu_exp, zero_sub, max_eq_left h1, e1, e2, eval_rename_sum_inr_eq_aeval_map]
  ring

theorem sum_representation {u : ℝ} (hu : 0 ≤ u) :
    (∑ k : Fin 3, (![12, -24, 12] : Fin 3 → ℝ) k * rexp (-(![1, 2, 3] : Fin 3 → ℝ) k * u)) =
      derivative_cubic_relu_exp 0 u := by
  rw [explicit_formula_additive_combinatorics_sieve hu, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, neg_mul]
  ring

theorem integral_zero_eq_four : ∫ u in Ioi (0 : ℝ), derivative_cubic_relu_exp 0 u = 4 := by
  have hE : ∀ σ : ℝ, 0 < σ →
      Integrable (fun u : ℝ => rexp (-(σ * u))) (volume.restrict (Ioi 0)) :=
    fun σ hσ => exp_integrable_on_positive_reals hσ
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => explicit_formula_additive_combinatorics_sieve (le_of_lt hu),
    integral_add, integral_sub]
  · simp only [integral_const_mul, integral_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1),
      integral_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2),
      integral_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3)]
    norm_num
  all_goals first
    | exact (hE _ (by norm_num)).const_mul _
    | exact ((hE _ (by norm_num)).const_mul _).sub ((hE _ (by norm_num)).const_mul _)

theorem integrable_on_times_continuous (T : ℝ) {t A B : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : Continuous f) (hfb : ∀ v, 0 ≤ v → |f v| ≤ A + B * v) :
    IntegrableOn (fun v => derivative_cubic_relu_exp T v * f v) (Ioi t) := by
  have hc := continuous_derivative_cubic_relu_exp T
  refine IntegrableOn.mono_set ?_ (Set.Ioi_subset_Ioi ht)
  refine (((exp_integrable_on_positive_reals one_pos).const_mul (12 * rexp T * A)).add
    ((integrable_t_times_exp_neg one_pos).const_mul (12 * rexp T * B))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v boolean_component_weight
  have hv' : (0 : ℝ) < v := boolean_component_weight
  obtain ⟨d0, d1⟩ := derivative_cubic_relu_exp_upper_bound T v
  have hfv := hfb v hv'.le
  have hAB : 0 ≤ A + B * v := (abs_nonneg _).trans hfv
  have hex : rexp (T - v) = rexp T * rexp (-v) := by rw [sub_eq_add_neg, Real.exp_add]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg d0]
  simp only [Pi.add_apply, one_mul]
  calc derivative_cubic_relu_exp T v * |f v| ≤ (12 * rexp (T - v)) * (A + B * v) :=
        mul_le_mul d1 hfv (abs_nonneg _) (by positivity)
    _ = 12 * rexp T * A * rexp (-v) + 12 * rexp T * B * (v * rexp (-v)) := by rw [hex]; ring

theorem abs_v_plus_bound {v : ℝ} (boolean_component_weight : 0 ≤ v) :
    |v + log_transformed_prime_integral v| ≤ 0 + 2 * v := by
  have h := lambert_w_abs_bound v
  rw [abs_of_nonneg boolean_component_weight] at h
  calc |v + log_transformed_prime_integral v| ≤ |v| + |log_transformed_prime_integral v| := abs_add_le _ _
    _ ≤ 0 + 2 * v := by rw [abs_of_nonneg boolean_component_weight]; linarith

end additive_combinatorics_sieve
