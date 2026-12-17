module
public import Proofs.squarefree_gap_density_4

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

namespace parity_decomposition_and_high_multiplicity

theorem finsupp_decompose_single {e : ℕ} (he : 2 ≤ e) : 2 * ((e - 3 * (e % 2)) / 2) + 3 * (e % 2) = e := by
  omega

theorem prime_factor_exponent_at_least_two {n p : ℕ} (hn : def_squarefree n) (hp : p ∈ n.primeFactors) :
    2 ≤ n.factorization p := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  exact (hpp.pow_dvd_iff_le_factorization hn.1.ne').1 (hn.2 p hpp hpd)

end parity_decomposition_and_high_multiplicity

open parity_decomposition_and_high_multiplicity in
theorem every_n_is_square_times_cube_squarefree_gap_density_3 : parity_decomposition_and_high_multiplicity := by
  intro n hn
  refine ⟨∏ p ∈ n.primeFactors, p ^ ((n.factorization p - 3 * (n.factorization p % 2)) / 2),
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2), ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.1.ne']
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm _ 2, mul_comm _ 3,
    finsupp_decompose_single (prime_factor_exponent_at_least_two hn hp)]

end bounded_height_framework.squarefree_gap_density
