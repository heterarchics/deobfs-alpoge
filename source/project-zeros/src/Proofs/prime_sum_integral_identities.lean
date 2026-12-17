module

public import Proofs.finite_difference_integral_kernel
public import Proofs.log_sum_integral_bounds

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology Set

theorem tsum_over_primes_as_tsum_over_naturals (f : ℕ → ℝ) :
    ∑' p : Nat.Primes, f p = ∑' n : ℕ, if n.Prime then f n else 0 := by
  rw [show (∑' n : ℕ, if n.Prime then f n else 0) = ∑' n : ℕ, {p : ℕ | p.Prime}.indicator f n from
    tsum_congr fun n => by simp [Set.indicator_apply]]
  exact tsum_subtype {p : ℕ | p.Prime} f

theorem integral_equals_prime_sum {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (Real.log x), (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) *
        weighted_log_sum_additive_combinatorics_sieve a (rexp v) =
      ∑' p : Nat.Primes, a p * Real.log p *
        (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') := by
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_norm_sq_nonneg : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  set t := Real.log x with h_t_def_2
  set t' := Real.log x' with h_t_prime_def_2
  set F : ℕ → ℝ → ℝ := fun n v => if n.Prime then a n * Real.log n *
    (max (v - Real.log n) 0 * weighted_exponential_kernel t v - max (v - Real.log n) 0 * weighted_exponential_kernel t' v) else 0
    with hF
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi t)) := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      exact ((kernel_hinge_integrable _ t ht).sub
        (kernel_hinge_integrable _ t' ht)).const_mul _
    · simp only [hF, hn, ↓reduceIte]
      exact integrable_zero _ _ _
  have complex_sign_to_zmod2 : ∀ n, ∫ v in Ioi t, F n v = if n.Prime then a n * Real.log n *
      (integrated_cutoff_function (x / n) / x - integrated_cutoff_function (x' / n) / x') else 0 := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast hn.pos
      rw [integral_const_mul, integral_sub (kernel_hinge_integrable _ t ht)
        (kernel_hinge_integrable _ t' ht), ← ratio_as_integral_of_kernel hx0 quadratic_form_real_part_nonnegativity
        le_rfl, ← ratio_as_integral_of_kernel (hx0.trans_le hxx) quadratic_form_real_part_nonnegativity h_norm_sq_nonneg]
    · simp [hF, hn]
  have house_nonneg_house_function_and_theta_polynomials : ∀ n v, 0 ≤ F n v := by
    intro n v
    simp only [hF]
    split_ifs with hn
    · refine mul_nonneg (mul_nonneg (ha n) (Real.log_natCast_nonneg n)) ?_
      rw [← mul_sub]
      exact mul_nonneg (le_max_right _ _) (kernel_monotone_difference_bound h_norm_sq_nonneg v).1
    · exact le_rfl
  have hW : IntegrableOn (fun v => (weighted_exponential_kernel t v - weighted_exponential_kernel t' v) *
      weighted_log_sum_additive_combinatorics_sieve a (rexp v)) (Ioi t) :=
    difference_integral_integrable hx hxx (weighted_prime_sum_continuous a)
      (weighted_prime_sum_nonneg ha)
      (fun v => (weighted_prime_sum_upper_bound ha' v).trans (f_exp_le_log4_exp v))
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ N v, ∑ n ∈ Finset.range N, F n v ≤
      (weighted_exponential_kernel t v - weighted_exponential_kernel t' v) * weighted_log_sum_additive_combinatorics_sieve a (rexp v) := by
    intro N v
    obtain ⟨K, hK⟩ := exists_nat_gt (rexp v)
    have hK' : rexp v < (max K N : ℕ) + 1 := by
      have : (K : ℝ) ≤ (max K N : ℕ) := by exact_mod_cast le_max_left K N
      linarith
    rw [weighted_prime_sum_formula a hK', Finset.mul_sum]
    have hsub : (Finset.range N).filter Nat.Prime ⊆ primes_up_to_additive_combinatorics_sieve_3 (max K N) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [primes_up_to_additive_combinatorics_sieve_3, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hn.2.pos, (hn.1.le.trans (le_max_right K N))⟩, hn.2⟩
    calc ∑ n ∈ Finset.range N, F n v
        = ∑ n ∈ (Finset.range N).filter Nat.Prime, (weighted_exponential_kernel t v - weighted_exponential_kernel t' v) *
            (a n * Real.log n * max (v - Real.log n) 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [hF]
          split_ifs
          · ring
          · rfl
      _ ≤ ∑ n ∈ primes_up_to_additive_combinatorics_sieve_3 (max K N), (weighted_exponential_kernel t v - weighted_exponential_kernel t' v) *
            (a n * Real.log n * max (v - Real.log n) 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
            mul_nonneg (kernel_monotone_difference_bound h_norm_sq_nonneg v).1
              (mul_nonneg (mul_nonneg (ha n) (Real.log_natCast_nonneg n)) (le_max_right _ _))
  have sum_abs_nonneg : Summable fun n => ∫ v in Ioi t, F n v := by
    refine summable_of_sum_range_le (c := ∫ v in Ioi t, (weighted_exponential_kernel t v - weighted_exponential_kernel t' v) *
      weighted_log_sum_additive_combinatorics_sieve a (rexp v)) (fun n => setIntegral_nonneg measurableSet_Ioi
        fun v _ => house_nonneg_house_function_and_theta_polynomials n v) fun N => ?_
    rw [← integral_finsetSum _ fun n _ => hint n]
    exact setIntegral_mono_on (integrable_finsetSum _ fun n _ => hint n) hW measurableSet_Ioi
      fun v _ => valuation_bound_estimate_discriminant_solution_decomposition N v
  have hnorm : ∀ n, ∫ v, ‖F n v‖ ∂(volume.restrict (Ioi t)) = ∫ v in Ioi t, F n v := fun n =>
    integral_congr_ae (Eventually.of_forall fun v => Real.norm_of_nonneg (house_nonneg_house_function_and_theta_polynomials n v))
  have hsum : Summable fun n => ∫ v, ‖F n v‖ ∂(volume.restrict (Ioi t)) := by
    simp_rw [hnorm]
    exact sum_abs_nonneg
  have hex := integral_tsum_of_summable_integral_norm hint hsum
  have existence_special_eigenvector : ∀ v, ∑' n, F n v =
      (weighted_exponential_kernel t v - weighted_exponential_kernel t' v) * weighted_log_sum_additive_combinatorics_sieve a (rexp v) := by
    intro v
    obtain ⟨N, hN⟩ := exists_nat_gt (rexp v)
    have hz : ∀ n ∉ Finset.Ioc 0 N, F n v = 0 := by
      intro n hn
      simp only [hF]
      split_ifs with hp
      · have hn1 : N < n := by
          simp only [Finset.mem_Ioc, not_and, not_le] at hn
          exact hn hp.pos
        have hlt : v < Real.log n := by
          rw [Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos)]
          have h1 : (N : ℝ) < n := by exact_mod_cast hn1
          linarith
        rw [max_eq_right (by linarith)]
        ring
      · rfl
    rw [tsum_eq_sum hz, weighted_prime_sum_formula a (N := N) (by linarith), Finset.mul_sum,
      primes_up_to_additive_combinatorics_sieve_3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hF]
    split_ifs
    · ring
    · ring
  calc ∫ v in Ioi t, (weighted_exponential_kernel t v - weighted_exponential_kernel t' v) * weighted_log_sum_additive_combinatorics_sieve a (rexp v)
      = ∫ v in Ioi t, ∑' n, F n v := by simp_rw [existence_special_eigenvector]
    _ = ∑' n, ∫ v in Ioi t, F n v := hex.symm
    _ = ∑' n : ℕ, if n.Prime then a n * Real.log n *
          (integrated_cutoff_function (x / n) / x - integrated_cutoff_function (x' / n) / x') else 0 :=
        tsum_congr complex_sign_to_zmod2
    _ = _ := (tsum_over_primes_as_tsum_over_naturals fun n => a n * Real.log n *
          (integrated_cutoff_function (x / n) / x - integrated_cutoff_function (x' / n) / x')).symm

theorem difference_of_smoothed_prime_sums {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    third_order_smoothed_derivative a α (Real.log x') - third_order_smoothed_derivative a α (Real.log x) =
      (∑' p : Nat.Primes, a p * Real.log p *
          (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x')) -
        4 * α * Real.log (x' / x) := by
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_norm_sq_nonneg : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have term_gynjer : Continuous fun v => weighted_log_sum_additive_combinatorics_sieve a (rexp v) * rexp (-v) :=
    (weighted_prime_sum_continuous a).mul (continuous_exp.comp continuous_neg)
  have h_bounded_poly : ∀ v, |weighted_log_sum_additive_combinatorics_sieve a (rexp v) * rexp (-v)| ≤ 2 := fun v => by
    simpa using weighted_prime_sum_normalized_bound ha ha' le_rfl zero_le_one v
  have full_sum_bounds_and_degree_inequality : IntegrableOn (fun v => weighted_log_sum_additive_combinatorics_sieve a (rexp v) * rexp (-v) *
      (cubic_relu_of_one_minus_exp (Real.log x) v - cubic_relu_of_one_minus_exp (Real.log x') v)) (Ioi 0) :=
    ((integrable_on_g_times_four_minus term_gynjer h_bounded_poly (Real.log x') 0).sub
      (integrable_on_g_times_four_minus term_gynjer h_bounded_poly (Real.log x) 0)).congr_fun
      (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have doubled_fin : IntegrableOn (fun v => α * (cubic_relu_of_one_minus_exp (Real.log x) v - cubic_relu_of_one_minus_exp (Real.log x') v))
      (Ioi 0) :=
    ((integrable_on_g_times_four_minus (continuous_const (y := α)) (M := |α|)
      (fun _ => le_rfl) (Real.log x') 0).sub (integrable_on_g_times_four_minus
        (continuous_const (y := α)) (M := |α|) (fun _ => le_rfl) (Real.log x) 0)).congr_fun
      (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∫ v in Ioi 0, weighted_log_sum_additive_combinatorics_sieve a (rexp v) * rexp (-v) *
      (cubic_relu_of_one_minus_exp (Real.log x) v - cubic_relu_of_one_minus_exp (Real.log x') v) =
      ∫ v in Ioi (Real.log x), (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) *
        weighted_log_sum_additive_combinatorics_sieve a (rexp v) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union
      (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := Real.log x)) measurableSet_Ioi
      (full_sum_bounds_and_degree_inequality.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_left))
      (full_sum_bounds_and_degree_inequality.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_right))]
    have hI : ∫ v in Ioc 0 (Real.log x), weighted_log_sum_additive_combinatorics_sieve a (rexp v) * rexp (-v) *
        (cubic_relu_of_one_minus_exp (Real.log x) v - cubic_relu_of_one_minus_exp (Real.log x') v) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun v boolean_component_weight => by
        rw [cubic_relu_exp_eq_zero_when_v_le_T boolean_component_weight.2, cubic_relu_exp_eq_zero_when_v_le_T (boolean_component_weight.2.trans h_norm_sq_nonneg), sub_zero, mul_zero]]
      exact integral_zero _ _
    rw [hI, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [weighted_exponential_kernel]
    ring
  unfold third_order_smoothed_derivative
  rw [finite_difference_difference_integral (lipschitz_series_exp_weighted ha ha' hα hα')
    (has_deriv_at_series_exp_weighted a α) (normalized_weighted_prime_sum_continuous a α)
    (weighted_prime_sum_normalized_bound ha ha' hα hα') ht h_norm_sq_nonneg]
  have hsplit : ∫ v in Ioi 0, (weighted_log_sum_additive_combinatorics_sieve a (rexp v) * rexp (-v) - α) *
      (cubic_relu_of_one_minus_exp (Real.log x) v - cubic_relu_of_one_minus_exp (Real.log x') v) =
      (∫ v in Ioi 0, weighted_log_sum_additive_combinatorics_sieve a (rexp v) * rexp (-v) *
        (cubic_relu_of_one_minus_exp (Real.log x) v - cubic_relu_of_one_minus_exp (Real.log x') v)) -
      ∫ v in Ioi 0, α * (cubic_relu_of_one_minus_exp (Real.log x) v - cubic_relu_of_one_minus_exp (Real.log x') v) := by
    rw [← integral_sub full_sum_bounds_and_degree_inequality doubled_fin]
    congr 1
    funext v
    ring
  rw [hsplit, integral_const_mul, kernel_integral_identity ht h_norm_sq_nonneg, house_zero_eq_zero_house_function_and_theta_polynomials,
    integral_equals_prime_sum ha ha' hx hxx, Real.log_div (by linarith) hx0.ne']
  ring

end additive_combinatorics_sieve
