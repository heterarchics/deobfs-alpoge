module
public import Proofs.arithmetic_progression_product

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem powerful_number_radical_bound {K m : ℕ} (hm : 0 < m)
    (h : ∀ p, p.Prime → K ≤ p → p ∣ m → p ^ 2 ∣ m) : radical_diophantine_approximation_height_bounds m ^ 2 ≤ product_small_prime_factors K m * m := by
  classical
  have hdvd : ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) ∣ m := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have pm_intertwining_2 := Nat.dvd_of_mem_primeFactors hp
    split_ifs with hK
    · exact dvd_pow_self p (hpp.factorization_pos_of_dvd hm.ne' pm_intertwining_2).ne'
    · exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hm.ne').1 (h p hpp (not_lt.1 hK) pm_intertwining_2))
  have hsplit : ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) =
      product_small_prime_factors K m * ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < K), p ^ 2 := by
    rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < K), product_small_prime_factors]
    congr 1
    · exact Finset.prod_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.1 hp).2
    · exact Finset.prod_congr rfl fun p hp => ite_eq_right (Finset.mem_filter.1 hp).2
  have delta_bound_hypothesis : radical_diophantine_approximation_height_bounds m ^ 2 = product_small_prime_factors K m ^ 2 * ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < K), p ^ 2 := by
    rw [radical_diophantine_approximation_height_bounds, ← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < K), mul_pow, product_small_prime_factors,
      Finset.prod_pow]
  calc radical_diophantine_approximation_height_bounds m ^ 2 = product_small_prime_factors K m * ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) := by
        rw [delta_bound_hypothesis, hsplit]; ring
    _ ≤ product_small_prime_factors K m * m := Nat.mul_le_mul_left _ (Nat.le_of_dvd hm hdvd)

end valuation_height_bounds_4
