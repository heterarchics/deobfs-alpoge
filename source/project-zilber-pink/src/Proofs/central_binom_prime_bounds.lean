module

public import Mathlib

@[expose] public section

open Finset
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_parameter_context

def primes_in_interval_prime_counting_binomial_bounds (n : ℕ) : Finset ℕ := (Ioc n (2 * n)).filter Nat.Prime

theorem central_binom_factorization_product_bound {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ range (2 * n / 3 + 1), p ^ n.centralBinom.factorization p
      ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  set f : ℕ → ℕ := fun p => p ^ n.centralBinom.factorization p
  set P := (range (2 * n / 3 + 1)).filter Nat.Prime
  have hP : ∏ p ∈ P, f p = ∏ p ∈ range (2 * n / 3 + 1), f p :=
    prod_filter_of_ne fun p _ h => by
      by_contra hp; exact h (by simp [f, Nat.factorization_eq_zero_of_not_prime _ hp])
  rw [← hP, ← prod_filter_mul_prod_filter_not P (· ≤ Nat.sqrt (2 * n))]
  gcongr
  · calc ∏ p ∈ P with p ≤ Nat.sqrt (2 * n), f p
          ≤ (2 * n) ^ (P.filter (· ≤ Nat.sqrt (2 * n))).card :=
          prod_le_pow_card _ _ _ fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ ≤ (2 * n) ^ Nat.sqrt (2 * n) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          calc _ ≤ (Icc 1 (Nat.sqrt (2 * n))).card := card_le_card fun p hp => by
                  simp only [P, mem_filter, mem_range] at hp
                  exact mem_Icc.2 ⟨hp.1.2.one_lt.le, hp.2⟩
            _ = _ := by simp
  · calc ∏ p ∈ P with ¬p ≤ Nat.sqrt (2 * n), f p ≤ ∏ p ∈ P, p := by
          refine (Finset.prod_le_prod (g := fun p => p) fun p hp => ?_).trans
            (prod_le_prod_of_subset_of_one_le (filter_subset _ _) fun p hp _ => ?_)
          · simp only [P, mem_filter] at hp
            calc f p ≤ p ^ 1 := Nat.pow_le_pow_right hp.1.2.pos
                    (Nat.factorization_choose_le_one (Nat.sqrt_lt'.1 (not_le.1 hp.2)))
              _ = p := pow_one p
          · exact (mem_filter.1 hp).2.one_lt.le
      _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow _

theorem central_binomial_coefficient_upper_bound {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)
      * (2 * n) ^ (primes_in_interval_prime_counting_binomial_bounds n).card := by
  set f : ℕ → ℕ := fun p => p ^ n.centralBinom.factorization p
  have hsub : range (2 * n / 3 + 1) ⊆ range (2 * n + 1) :=
    range_subset_range.2 (by omega)
  have h_det_norm_lower_bound : ∏ p ∈ range (2 * n + 1) \ range (2 * n / 3 + 1), f p
      = ∏ p ∈ primes_in_interval_prime_counting_binomial_bounds n, f p := by
    refine (prod_subset (fun p hp => ?_) fun p hp hq => ?_).symm
    · simp only [primes_in_interval_prime_counting_binomial_bounds, mem_filter, mem_Ioc] at hp
      simp only [mem_sdiff, mem_range]; omega
    · simp only [mem_sdiff, mem_range, primes_in_interval_prime_counting_binomial_bounds, mem_filter, mem_Ioc, not_and] at hp hq
      by_cases hp' : p.Prime
      · have : p ≤ n := by by_contra h; exact hq ⟨by omega, by omega⟩ hp'
        simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn this (by omega)]
      · simp [f, Nat.factorization_eq_zero_of_not_prime _ hp']
  rw [← Nat.prod_pow_factorization_centralBinom, ← prod_sdiff hsub, h_det_norm_lower_bound, mul_comm]
  gcongr
  · exact central_binom_factorization_product_bound (by omega)
  · exact prod_le_pow_card _ _ _ fun p _ => Nat.pow_factorization_choose_le (by omega)

theorem log_lower_bound_for_n_over_three {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) / 3 ≤
      (Nat.sqrt (2 * n) + (primes_in_interval_prime_counting_binomial_bounds n).card + 1 : ℝ) * Real.log (2 * n) := by
  set k := Nat.sqrt (2 * n) + (primes_in_interval_prime_counting_binomial_bounds n).card + 1 with hk
  set m := n - 2 * n / 3 with hm
  have key : 4 ^ m < (2 * n) ^ k := by
    refine Nat.lt_of_mul_lt_mul_left (a := 4 ^ (2 * n / 3)) ?_
    rw [← pow_add, show 2 * n / 3 + m = n by omega]
    calc 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n hn
      _ ≤ (2 * n) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)
            * (2 * n) ^ (primes_in_interval_prime_counting_binomial_bounds n).card) := by
          gcongr; · omega
          exact central_binomial_coefficient_upper_bound (by omega)
      _ = 4 ^ (2 * n / 3) * (2 * n) ^ k := by rw [hk]; ring
  have strict_fderiv_matrix_exp : (4 : ℝ) ^ m < (2 * n : ℝ) ^ k := by exact_mod_cast key
  have nonvanishing_log_representation := Real.log_lt_log (by positivity) strict_fderiv_matrix_exp
  rw [Real.log_pow, Real.log_pow, hk] at nonvanishing_log_representation
  push_cast at nonvanishing_log_representation
  have h3 : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
  have h4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; have := Real.log_two_gt_d9; norm_num at *
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) m)
  linarith

theorem card_lower_bound_from_power {n : ℕ} {y : ℝ} (hy : 361 ^ 2 ≤ y) (hn : y ^ 10 ≤ 2 * n) :
    y ^ 9 ≤ (primes_in_interval_prime_counting_binomial_bounds n).card := by
  set N : ℝ := 2 * n
  set u : ℝ := N ^ ((20 : ℕ)⁻¹ : ℝ)
  have valuation_bound_submodule_2 : 0 ≤ N := by positivity
  have hu : u ^ 20 = N := Real.rpow_inv_natCast_pow valuation_bound_submodule_2 (by norm_num)
  have hu0 : 0 ≤ u := by positivity
  have h_y_le_u_sq : y ≤ u ^ 2 :=
    (pow_le_pow_iff_left₀ (by linarith) (by positivity) (by norm_num : 10 ≠ 0)).1
    (by rw [← pow_mul]; norm_num; linarith)
  have h_lower_bound_361 : 361 ≤ u :=
    (pow_le_pow_iff_left₀ (by norm_num) hu0 (by norm_num : 2 ≠ 0)).1 (by linarith)
  have h_n_ge_four : 4 ≤ n := by
    have : y ≤ y ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    by_contra h; have : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
    linarith
  by_contra hc
  rw [not_le] at hc
  have hs : (Nat.sqrt (2 * n) : ℝ) ≤ u ^ 10 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).1 ?_
    rw [← pow_mul, hu]; simp only [N]; exact_mod_cast Nat.sqrt_le' (2 * n)
  have one_le_pow_eighteen : u ^ 10 ≤ u ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h1 : (1 : ℝ) ≤ u ^ 18 := one_le_pow₀ (by linarith)
  have hc' : ((primes_in_interval_prime_counting_binomial_bounds n).card : ℝ) ≤ u ^ 18 :=
    hc.le.trans (by rw [show 18 = 2 * 9 by rfl, pow_mul]; gcongr)
  have hL : Real.log N ≤ 20 * u := by
    rw [← hu, Real.log_pow]; push_cast; linarith [Real.log_le_self hu0]
  have l_pos : 0 ≤ Real.log N := Real.log_nonneg (by rw [← hu]; exact one_le_pow₀ (by linarith))
  have := log_lower_bound_for_n_over_three h_n_ge_four
  have log_bound_2 : u ^ 20 / 6 ≤ 3 * u ^ 18 * (20 * u) := by
    rw [hu]; calc N / 6 = (n : ℝ) / 3 := by simp only [N]; ring
      _ ≤ _ := this
      _ ≤ _ := mul_le_mul (by linarith) hL l_pos (by positivity)
  have u_pow_pos : 0 < u ^ 19 := by positivity
  nlinarith [show u ^ 20 = u * u ^ 19 by ring, show 3 * u ^ 18 * (20 * u) = 60 * u ^ 19 by ring,
    mul_le_mul_of_nonneg_right h_lower_bound_361 u_pow_pos.le]

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_parameter_context
