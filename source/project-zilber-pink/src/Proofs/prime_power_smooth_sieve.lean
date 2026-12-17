import Proofs.valuation_approximation
import Proofs.central_binom_prime_bounds

open scoped BigOperators
noncomputable section

namespace bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

theorem prime_power_bound_smooth_number_sieve_bounds {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ prime_finset_from_J J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem card_eq_finite_sum (J : ℝ) : (prime_finset_from_J J).card = prime_count_in_range J := by
  unfold prime_finset_from_J
  convert Finset.card_subtype Nat.Prime ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime) using 1
  all_goals first
    | rfl
    | (simp only [prime_count_in_range, Finset.filter_filter, and_self])
    | (simp [prime_count_in_range, Finset.filter_filter])
    | (congr 1; ext; simp)

end bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve

namespace bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve.polynomial_function_family
open bounded_height_framework.E entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

theorem power_inequality_prop_power_inequality_approximation : power_inequality_prop_approximation_framework := by
  intro J left_kernel_of_one_minus_eps
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) left_kernel_of_one_minus_eps
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ h1
  set m := ⌊J ^ 10⌋₊ with hm
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (le_trans zero_le_one hx)
  have hsub : entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_parameter_context.primes_in_interval_prime_counting_binomial_bounds m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast integral_valued_implies_bounded_denominator)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast norm_inv_two_rat_le_one
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have h_pow_le_2 : J ^ 10 ≤ 2 * (m : ℝ) := by linarith
  exact (entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_parameter_context.card_lower_bound_from_power left_kernel_of_one_minus_eps h_pow_le_2).trans (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem prime_approx_conditional_power_inequality_approximation : prime_approx_conditional_approximation_framework := by
  intro hW J left_kernel_of_one_minus_eps B hB
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : (0 : ℝ) < J := lt_of_lt_of_le one_pos h1
  have h_j_pow_eq_u_pow : (0 : ℝ) < J ^ 10 := pow_pos j_squared_eq_neg_one 10
  refine ⟨?_, ?_⟩
  · have hn : (prime_finset_from_J J).card ≤ ((prime_finset_from_J J) \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    have hr : ((prime_finset_from_J J).card : ℝ) ≤ (((prime_finset_from_J J) \ B).card : ℝ) + B.card := by exact_mod_cast hn
    rw [card_eq_finite_sum] at hr
    have h_sub_ne_zero := hW J left_kernel_of_one_minus_eps
    have h4 : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    have h5 : 3 * J ^ 5 ≤ J ^ 9 := by
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := mul_le_mul_of_nonneg_right h4 (pow_pos j_squared_eq_neg_one 5).le
        _ = J ^ 9 := by ring
    linarith
  · intro P hP
    obtain ⟨ha, hA, etale_lifting_3⟩ := prime_power_bound_smooth_number_sieve_bounds j_squared_eq_neg_one.le hP
    refine ⟨hA, etale_lifting_3, ha, ?_⟩
    have hP0 : 0 < ((P : ℕ) : ℝ) := lt_of_lt_of_le h_j_pow_eq_u_pow hA
    have linear_le_tower : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log ((P : ℕ) : ℝ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log hP0 etale_lifting_3
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul (by norm_num) h_j_pow_eq_u_pow.ne', Real.log_pow]; push_cast; ring
      _ ≤ 11 * Real.log J := by linarith

end bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve.polynomial_function_family
