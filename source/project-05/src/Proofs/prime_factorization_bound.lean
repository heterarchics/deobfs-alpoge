module
public import Proofs.squarefree_gap_density_6

public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds

namespace high_multiplicity_part

private theorem power_inequality_with_factorization (p e : ℕ) (he : 1 ≤ e) :
    (if 2 ≤ e then p ^ e else 1) * p ^ 2 ≤ (p ^ e) ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · split_ifs <;> simp [Nat.zero_pow (by omega : 0 < e)]
  split_ifs with h2
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  · obtain rfl : e = 1 := by omega
    simp

private theorem factorization_product_formula_high_multiplicity_part (m : ℕ) :
    high_multiplicity_part_2 m = ∏ p ∈ m.primeFactors,
      (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) := by
  rw [high_multiplicity_part_2, Finset.prod_filter]

end high_multiplicity_part

open high_multiplicity_part in
theorem largest_prime_factor_sq_bound_squarefree_gap_density_2 : high_multiplicity_part := by
  intro m hm
  have H_product_rule : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  calc high_multiplicity_part_2 m * radical_diophantine_approximation_height_bounds m ^ 2
      = ∏ p ∈ m.primeFactors,
          (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) * p ^ 2 := by
        rw [factorization_product_formula_high_multiplicity_part, radical_diophantine_approximation_height_bounds, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    _ ≤ ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
        refine Finset.prod_le_prod fun p hp => power_inequality_with_factorization p _ ?_
        exact (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm.ne'
          (Nat.dvd_of_mem_primeFactors hp))
    _ = m ^ 2 := by rw [Finset.prod_pow, H_product_rule]

end bounded_height_framework.squarefree_gap_density
