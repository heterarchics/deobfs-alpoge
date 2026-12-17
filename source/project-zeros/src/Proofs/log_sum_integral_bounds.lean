module

public import Proofs.weighted_exponential_kernel

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology Set

theorem nonneg_additive_combinatorics_sieve_7 (S : Finset ℕ) (v : ℝ) : 0 ≤ log_sum_with_hinge S v :=
  Finset.sum_nonneg fun p _ => mul_nonneg (Real.log_natCast_nonneg p) (le_max_right _ _)

theorem continuous_additive_combinatorics_sieve (S : Finset ℕ) : Continuous (log_sum_with_hinge S) := by
  unfold log_sum_with_hinge
  exact continuous_finsetSum _ fun p _ => by fun_prop

theorem le_exp_bound_additive_combinatorics_sieve {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (v : ℝ) :
    log_sum_with_hinge S v ≤ chebyshev_theta_sum (rexp v) := by
  have hN : rexp v < (max (S.sup id) ⌈rexp v⌉₊ : ℕ) + 1 := by
    have h1 := Nat.le_ceil (rexp v)
    have h2 : (⌈rexp v⌉₊ : ℝ) ≤ (max (S.sup id) ⌈rexp v⌉₊ : ℕ) := by
      exact_mod_cast le_max_right _ _
    linarith
  rw [chebyshev_second_expansion hN]
  unfold log_sum_with_hinge
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg p) (le_max_right _ _))
  simp only [primes_up_to_additive_combinatorics_sieve_3, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨(hS p hp).pos, (Finset.le_sup (f := id) hp).trans (le_max_left _ _)⟩, hS p hp⟩

theorem difference_integral_pointwise_bound {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {g : ℝ → ℝ} {v : ℝ}
    (hg0 : 0 ≤ g v) (hg : g v ≤ Real.log 4 * rexp v) :
    (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) * g v ≤
      12 * Real.log 4 * x' * rexp (-v) := by
  have hx0 : 0 < x := by linarith
  have h_log_height_nonneg : 0 < x' := by linarith
  have h_reg_cond : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  obtain ⟨_, ceiling_quotient_formula⟩ := kernel_monotone_difference_bound h_reg_cond v
  have homogeneous_form_eval_diophantine_approximation_main_2 : rexp (-v) * rexp v = 1 := by rw [← Real.exp_add]; simp
  calc (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) * g v
      ≤ (12 * rexp (Real.log x' - v) * rexp (-v)) * (Real.log 4 * rexp v) :=
        mul_le_mul ceiling_quotient_formula hg hg0 (by positivity)
    _ = 12 * Real.log 4 * x' * rexp (-v) := by
      rw [Real.exp_sub, Real.exp_log h_log_height_nonneg, div_eq_mul_inv, ← Real.exp_neg]
      linear_combination (12 * Real.log 4 * x' * rexp (-v)) * homogeneous_form_eval_diophantine_approximation_main_2

theorem difference_integral_integrable {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {g : ℝ → ℝ}
    (alg_elem_in_bot_over_alg_closed : Continuous g) (hg0 : ∀ v, 0 ≤ g v) (hg : ∀ v, g v ≤ Real.log 4 * rexp v) :
    IntegrableOn (fun v => (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) * g v)
      (Ioi (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have h_reg_cond : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have h1 := continuous_cubic_relu_exp (Real.log x)
  have h2 := continuous_cubic_relu_exp (Real.log x')
  have hcont : Continuous fun v =>
      (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) * g v := by
    unfold weighted_exponential_kernel
    fun_prop
  have hE : IntegrableOn (fun v => 12 * Real.log 4 * x' * rexp (-v)) (Ioi (Real.log x)) := by
    have h := (exp_neg_integrableOn_Ioi (Real.log x) one_pos).const_mul (12 * Real.log 4 * x')
    simp only [neg_mul, one_mul] at h
    exact h
  refine hE.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  obtain ⟨drop_first_var_aeval, _⟩ := kernel_monotone_difference_bound h_reg_cond v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg drop_first_var_aeval (hg0 v))]
  exact difference_integral_pointwise_bound hx hxx (hg0 v) (hg v)

theorem difference_integral_decay_bound {x x' Z : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z)
    {g : ℝ → ℝ} (hg0 : ∀ v, 0 ≤ g v) (hg : ∀ v, g v ≤ Real.log 4 * rexp v)
    (h_u_mem_2 : ∀ v, v ≤ Real.log Z → g v = 0) :
    ∫ v in Ioi (Real.log x), (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) * g v ≤
      12 * Real.log 4 * x' / Z := by
  have hx0 : 0 < x := by linarith
  have h_reg_cond : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hc : 0 ≤ 12 * Real.log 4 * x' := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    have : 0 < x' := by linarith
    positivity
  obtain ⟨B, b_def⟩ : ∃ B : ℝ → ℝ,
      B = Set.indicator (Ioi (Real.log Z)) fun v => 12 * Real.log 4 * x' * rexp (-v) := ⟨_, rfl⟩
  have hBi : Integrable B := by
    rw [b_def]
    refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
    have h := (exp_neg_integrableOn_Ioi (Real.log Z) one_pos).const_mul (12 * Real.log 4 * x')
    simp only [neg_mul, one_mul] at h
    exact h
  have hB : ∫ v, B v = 12 * Real.log 4 * x' / Z := by
    rw [b_def, integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_neg_Ioi,
      Real.exp_neg, Real.exp_log (by linarith), div_eq_mul_inv]
  have existence_special_eigenvector : ∀ v, (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) * g v ≤ B v := by
    intro v
    by_cases boolean_component_weight : Real.log Z < v
    · rw [b_def, Set.indicator_of_mem (Set.mem_Ioi.2 boolean_component_weight)]
      exact difference_integral_pointwise_bound hx hxx (hg0 v) (hg v)
    · rw [h_u_mem_2 v (not_lt.1 boolean_component_weight), mul_zero, b_def, Set.indicator_of_notMem (fun h => boolean_component_weight (Set.mem_Ioi.1 h))]
  have hB0 : ∀ v, 0 ≤ B v := fun v => by
    rw [b_def]
    exact Set.indicator_nonneg (fun v _ => mul_nonneg hc (Real.exp_pos _).le) v
  calc ∫ v in Ioi (Real.log x), (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) * g v
      ≤ ∫ v in Ioi (Real.log x), B v :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun v => mul_nonneg (kernel_monotone_difference_bound h_reg_cond v).1 (hg0 v))
          hBi.integrableOn (Eventually.of_forall existence_special_eigenvector)
    _ ≤ ∫ v, B v := setIntegral_le_integral hBi (Eventually.of_forall hB0)
    _ = 12 * Real.log 4 * x' / Z := hB

end additive_combinatorics_sieve
