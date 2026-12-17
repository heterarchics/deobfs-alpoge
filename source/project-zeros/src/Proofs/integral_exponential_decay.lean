module

public import Proofs.integral_shift_identities

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology Set

theorem integral_sum_inequality {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {N : ℕ}
    (hN : 1 ≤ N) :
    ∫ v in Ioi (Real.log x),
        (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) * chebyshev_theta_sum (rexp v) ≤
      ∑ p ∈ primes_up_to_additive_combinatorics_sieve_3 N, Real.log p *
          (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') +
        12 * Real.log 4 * x' / N := by
  have hprime : ∀ p ∈ primes_up_to_additive_combinatorics_sieve_3 N, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hP := chebyshev_second_continuous
  have hQ := continuous_additive_combinatorics_sieve (primes_up_to_additive_combinatorics_sieve_3 N)
  have prime_le_pb : ∀ v, log_sum_with_hinge (primes_up_to_additive_combinatorics_sieve_3 N) v ≤ Real.log 4 * rexp v := fun v =>
    (le_exp_bound_additive_combinatorics_sieve hprime v).trans (f_exp_le_log4_exp v)
  have i_two_ge_one := difference_integral_integrable hx hxx hQ (nonneg_additive_combinatorics_sieve_7 _) prime_le_pb
  have hg0 : ∀ v, 0 ≤ chebyshev_theta_sum (rexp v) - log_sum_with_hinge (primes_up_to_additive_combinatorics_sieve_3 N) v := fun v =>
    sub_nonneg.2 (le_exp_bound_additive_combinatorics_sieve hprime v)
  have h_valuation_bound : ∀ v, chebyshev_theta_sum (rexp v) - log_sum_with_hinge (primes_up_to_additive_combinatorics_sieve_3 N) v ≤ Real.log 4 * rexp v :=
    fun v => by linarith [f_exp_le_log4_exp v, nonneg_additive_combinatorics_sieve_7 (primes_up_to_additive_combinatorics_sieve_3 N) v]
  have alpha_plus_three_le_two_pow_i_two := difference_integral_integrable hx hxx
    (g := fun v => chebyshev_theta_sum (rexp v) - log_sum_with_hinge (primes_up_to_additive_combinatorics_sieve_3 N) v) (hP.sub hQ) hg0 h_valuation_bound
  have h_u_mem_2 : ∀ v, v ≤ Real.log N → chebyshev_theta_sum (rexp v) - log_sum_with_hinge (primes_up_to_additive_combinatorics_sieve_3 N) v = 0 := by
    intro v boolean_component_weight
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast hN
    have homogeneous_form_eval_diophantine_approximation_main_2 : rexp v < N + 1 := by
      have := (Real.exp_le_exp.2 boolean_component_weight).trans_eq (Real.exp_log valuation_bound_submodule_2)
      linarith
    rw [chebyshev_second_expansion homogeneous_form_eval_diophantine_approximation_main_2, log_sum_with_hinge, sub_self]
  have hsplit : ∫ v in Ioi (Real.log x),
      (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) * chebyshev_theta_sum (rexp v) =
      (∫ v in Ioi (Real.log x), (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) *
        log_sum_with_hinge (primes_up_to_additive_combinatorics_sieve_3 N) v) +
      ∫ v in Ioi (Real.log x), (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) *
        (chebyshev_theta_sum (rexp v) - log_sum_with_hinge (primes_up_to_additive_combinatorics_sieve_3 N) v) := by
    rw [← integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hsplit, sum_log_ratio_equals_integral_difference (fun p hp => (hprime p hp).pos) hx hxx]
  have htail := difference_integral_decay_bound hx hxx (by exact_mod_cast hN) hg0 h_valuation_bound h_u_mem_2
  linarith

theorem delta_condition_implies_property {δ : ℝ} (hδ : δ ≤ 1) (h : prime_sum_log_difference_bound δ) : prime_sum_smooth_error_bound δ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 6 * Real.log 4, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with x hx hx1
  obtain ⟨x', hx', Z, one_point_weighted_sum_probabilistic_independence_bounds, hsum⟩ := hx
  refine ⟨x', hx', fun S hS => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ x' := by linarith
  have h_log_height_nonneg : 0 < x' := by linarith
  have jac_det_field : 1 ≤ Z := by nlinarith
  have h_z_nonneg : 0 < Z := by linarith
  have h_log_four : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnn : ∀ p : ℕ, p.Prime → 0 ≤ Real.log p *
      (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') :=
    fun p hp => mul_nonneg (Real.log_natCast_nonneg p)
      (log_ratio_nonneg_subtraction hx1 hxx (by exact_mod_cast hp.pos))
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  have hA : ∑ p ∈ S with p ≤ ⌊Z⌋₊, Real.log p *
      (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      (fun p hp _ => hnn p (Finset.mem_filter.1 hp).2)
    obtain ⟨hpS, prime_int_p⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 prime_int_p, hS p hpS⟩
  have h_cd_positive : ∀ p ∈ S.filter (fun p => ¬p ≤ ⌊Z⌋₊), p.Prime := fun p hp =>
    hS p (Finset.mem_filter.1 hp).1
  have hB : ∑ p ∈ S with ¬p ≤ ⌊Z⌋₊, Real.log p *
      (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') ≤
      12 * Real.log 4 * x' / Z := by
    rw [sum_log_ratio_equals_integral_difference (fun p hp => (h_cd_positive p hp).pos) hx1 hxx]
    refine difference_integral_decay_bound hx1 hxx jac_det_field (nonneg_additive_combinatorics_sieve_7 _)
      (fun v => (le_exp_bound_additive_combinatorics_sieve h_cd_positive v).trans (f_exp_le_log4_exp v)) (fun v boolean_component_weight => ?_)
    refine Finset.sum_eq_zero fun p hp => ?_
    have prime_int_p : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
    have nonvanishing_log_representation : Real.log Z < Real.log p := Real.log_lt_log h_z_nonneg prime_int_p
    rw [max_eq_right (by linarith), mul_zero]
  have spectrum_map_comp : 12 * Real.log 4 * x' / Z ≤ 6 * Real.log 4 * x ^ (-δ) := by
    have e1 : x' / Z ≤ 1 / (2 * x) := by
      rw [div_le_div_iff₀ h_z_nonneg (by positivity)]
      nlinarith
    have e2 : x⁻¹ ≤ x ^ (-δ) := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (-1 : ℝ) ≤ -δ)
      rwa [Real.rpow_neg_one] at this
    calc 12 * Real.log 4 * x' / Z = 12 * Real.log 4 * (x' / Z) := by ring
      _ ≤ 12 * Real.log 4 * (1 / (2 * x)) := by gcongr
      _ = 6 * Real.log 4 * x⁻¹ := by field_simp; ring
      _ ≤ 6 * Real.log 4 * x ^ (-δ) := by gcongr
  nlinarith

theorem exponential_decay_bound_additive_combinatorics_sieve {δ : ℝ} (delta_lower_bound_2 : δ ≤ 1) (h : prime_sum_smooth_error_bound δ) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∃ t' ≥ t + Real.log 2,
      specific_real_function_via_integral_transform t' - specific_real_function_via_integral_transform t ≤ C * rexp (-δ * t) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht height_of_finite_family_nonneg
  obtain ⟨x', hx', hS⟩ := ht
  have hx1 : 1 ≤ rexp t := Real.one_le_exp height_of_finite_family_nonneg
  have hx0 : 0 < rexp t := Real.exp_pos t
  have hxx : rexp t ≤ x' := by linarith
  have h_log_height_nonneg : 0 < x' := by linarith
  refine ⟨Real.log x', ?_, ?_⟩
  · have h2 : Real.log (2 * rexp t) ≤ Real.log x' := Real.log_le_log (by positivity) hx'
    rw [Real.log_mul (by norm_num) hx0.ne', Real.log_exp] at h2
    linarith
  · have fiber_product_construction := log_integral_difference_identity hx1 hxx
    rw [Real.log_exp] at fiber_product_construction
    have hbound : ∀ N : ℕ, 1 ≤ N → 4 * (Real.log x' - t) +
        (specific_real_function_via_integral_transform (Real.log x') - specific_real_function_via_integral_transform t) ≤
        4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) + 12 * Real.log 4 * x' / N := by
      intro N hN
      have h1 := integral_sum_inequality hx1 hxx hN
      rw [Real.log_exp, fiber_product_construction] at h1
      have h2 := hS (primes_up_to_additive_combinatorics_sieve_3 N) (fun p hp => (Finset.mem_filter.1 hp).2)
      linarith
    have hlim : Tendsto (fun N : ℕ => 4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) +
        12 * Real.log 4 * x' / N) atTop (𝓝 (4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ))) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (12 * Real.log 4 * x'))
    have hle := ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hbound)
    have log_le_id : Real.log (x' / rexp t) = Real.log x' - t := by
      rw [Real.log_div h_log_height_nonneg.ne' hx0.ne', Real.log_exp]
    have house_pow_le_pow_house : rexp t ^ (-δ) = rexp (-δ * t) := by
      rw [Real.rpow_def_of_pos hx0, Real.log_exp]
      ring_nf
    rw [log_le_id, house_pow_le_pow_house] at hle
    linarith

end additive_combinatorics_sieve
