module

public import Proofs.sieve_density_frobenius
public import Proofs.chebyshev_theta_deriv
public import Proofs.lambert_w_transform

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

theorem weighted_prime_sum_formula (a : ℕ → ℝ) {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    weighted_log_sum_additive_combinatorics_sieve a (exp u) = ∑ p ∈ primes_up_to_additive_combinatorics_sieve_3 N, a p * log p * max (u - log p) 0 := by
  rw [weighted_log_sum_additive_combinatorics_sieve, prime_sum_reindex hN]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by
    simp only [primes_up_to_additive_combinatorics_sieve_3, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact_mod_cast hp.1.1
  split_ifs with h
  · rw [log_div (exp_pos u).ne' hp0.ne', log_exp, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith [not_le.mp h]), mul_zero]

theorem weighted_prime_sum_continuous (a : ℕ → ℝ) :
    Continuous fun u : ℝ => weighted_log_sum_additive_combinatorics_sieve a (exp u) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun v => ∑ p ∈ primes_up_to_additive_combinatorics_sieve_3 N, a p * log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => weighted_log_sum_additive_combinatorics_sieve a (exp v) := by
    filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v boolean_component_weight
    exact (weighted_prime_sum_formula a (by linarith)).symm
  refine ContinuousAt.congr ?_ homogeneous_form_eval_diophantine_approximation_main_2
  exact (continuous_finsetSum _ fun p _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).continuousAt

theorem weighted_prime_sum_nonneg {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (u : ℝ) :
    0 ≤ weighted_log_sum_additive_combinatorics_sieve a (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [weighted_prime_sum_formula a (by linarith)]
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (ha p) (log_natCast_nonneg p)) (le_max_right _ _)

theorem weighted_prime_sum_upper_bound {a : ℕ → ℝ} (ha' : ∀ p, a p ≤ 1) (u : ℝ) :
    weighted_log_sum_additive_combinatorics_sieve a (exp u) ≤ chebyshev_theta_sum (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [weighted_prime_sum_formula a (by linarith), chebyshev_second_expansion (by linarith)]
  refine Finset.sum_le_sum fun p _ => ?_
  have h0 : 0 ≤ log (p : ℝ) * max (u - log p) 0 :=
    mul_nonneg (log_natCast_nonneg p) (le_max_right _ _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left h0 (ha' p)

theorem weighted_prime_sum_normalized_bound {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (u : ℝ) :
    |weighted_log_sum_additive_combinatorics_sieve a (exp u) * exp (-u) - α| ≤ 2 := by
  have h1 := weighted_prime_sum_nonneg ha u
  have h2 := (weighted_prime_sum_upper_bound ha' u).trans (f_exp_le_log4_exp u)
  have he : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hpos : 0 < exp (-u) := exp_pos _
  have h4 : log (4 : ℝ) < 2 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
    linarith [log_two_lt_d9]
  have hA : 0 ≤ weighted_log_sum_additive_combinatorics_sieve a (exp u) * exp (-u) := mul_nonneg h1 hpos.le
  have hB : weighted_log_sum_additive_combinatorics_sieve a (exp u) * exp (-u) ≤ log 4 := by
    calc weighted_log_sum_additive_combinatorics_sieve a (exp u) * exp (-u) ≤ log 4 * exp u * exp (-u) :=
          mul_le_mul_of_nonneg_right h2 hpos.le
      _ = log 4 := by rw [mul_assoc, he, mul_one]
  rw [abs_le]
  constructor <;> linarith

theorem weighted_prime_sum_normalized_bound_general {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) (α u : ℝ) :
    |weighted_log_sum_additive_combinatorics_sieve a (exp u) * exp (-u) - α| ≤ 2 + |α| := by
  have h := weighted_prime_sum_normalized_bound ha ha' le_rfl zero_le_one u
  rw [sub_zero] at h
  calc |weighted_log_sum_additive_combinatorics_sieve a (exp u) * exp (-u) - α|
      ≤ |weighted_log_sum_additive_combinatorics_sieve a (exp u) * exp (-u)| + |α| := abs_sub _ _
    _ ≤ 2 + |α| := by linarith

theorem normalized_weighted_prime_sum_continuous (a : ℕ → ℝ) (α : ℝ) :
    Continuous fun u : ℝ => weighted_log_sum_additive_combinatorics_sieve a (exp u) * exp (-u) - α :=
  ((weighted_prime_sum_continuous a).mul (continuous_exp.comp continuous_neg)).sub
    continuous_const

theorem has_deriv_at_series_exp_weighted (a : ℕ → ℝ) (α t : ℝ) :
    HasDerivAt (smoothed_log_integral a α)
      (weighted_log_sum_additive_combinatorics_sieve a (exp t) * exp (-t) - α) t :=
  ((normalized_weighted_prime_sum_continuous a α).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_series_exp_weighted (a : ℕ → ℝ) (α : ℝ) :
    Continuous (smoothed_log_integral a α) :=
  continuous_iff_continuousAt.2 fun t => (has_deriv_at_series_exp_weighted a α t).continuousAt

theorem abs_bound_series_exp_weighted {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1)
    (α t : ℝ) : |smoothed_log_integral a α t| ≤ (2 + |α|) * |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 2 + |α|)
    (f := fun u : ℝ => weighted_log_sum_additive_combinatorics_sieve a (exp u) * exp (-u) - α)
    fun u _ => by rw [Real.norm_eq_abs]; exact weighted_prime_sum_normalized_bound_general ha ha' α u
  simpa [smoothed_log_integral, Real.norm_eq_abs] using h

theorem lipschitz_series_exp_weighted {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    LipschitzWith 2 (smoothed_log_integral a α) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hc := normalized_weighted_prime_sum_continuous a α
  rw [Real.dist_eq, Real.dist_eq, smoothed_log_integral, smoothed_log_integral,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 2)
    (f := fun u : ℝ => weighted_log_sum_additive_combinatorics_sieve a (exp u) * exp (-u) - α)
    fun u _ => by rw [Real.norm_eq_abs]; exact weighted_prime_sum_normalized_bound ha ha' hα hα' u
  rw [Real.norm_eq_abs] at hb
  simpa using hb

end additive_combinatorics_sieve
