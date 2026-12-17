module
public import Proofs.separable_radical_bound

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

namespace radical_prime_factorization

theorem radical_as_prime_factorization_product (S : Finset ℕ) (k : ℕ) :
    product_over_prime_subset S k = ∏ p ∈ k.primeFactors with p ∈ S, p ^ k.factorization p := by
  unfold product_over_prime_subset
  symm
  apply Finset.prod_subset
  · intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.2, hp.1.1⟩
  · intro p hp hnot
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp hnot
    have hk : k.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
      exact fun h => hnot ⟨h, hp.1⟩
    simp [hk]

end radical_prime_factorization

open radical_prime_factorization in
theorem radical_product_bound_squarefree_gap_density_2 : radical_prime_factorization := by
  intro S k hk
  set P := fun p : ℕ => p ∈ S
  have delta_bound_hypothesis : radical_diophantine_approximation_height_bounds k = (∏ p ∈ k.primeFactors with P p, p) *
      ∏ p ∈ k.primeFactors with ¬ P p, p :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hk' : k = (∏ p ∈ k.primeFactors with P p, p ^ k.factorization p) *
      ∏ p ∈ k.primeFactors with ¬ P p, p ^ k.factorization p := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_factorization_pow_eq_self hk.ne').symm
  have hsub : ∏ p ∈ k.primeFactors with P p, p ≤ ∏ p ∈ S with p.Prime, p := by
    apply Nat.le_of_dvd
    · exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos
    · apply Finset.prod_dvd_prod_of_subset
      intro p hp
      simp only [P, Finset.mem_filter, Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.2, hp.1.1⟩
  have house_pow_le_pow_house : ∏ p ∈ k.primeFactors with ¬ P p, p ≤
      ∏ p ∈ k.primeFactors with ¬ P p, p ^ k.factorization p := by
    apply Finset.prod_le_prod
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).1
    apply Nat.le_self_pow
    rw [← Nat.support_factorization] at hp'
    exact Finsupp.mem_support_iff.1 hp'
  rw [radical_as_prime_factorization_product, delta_bound_hypothesis]
  conv_rhs => rw [hk']
  calc (∏ p ∈ k.primeFactors with P p, p) * (∏ p ∈ k.primeFactors with ¬ P p, p) *
        ∏ p ∈ k.primeFactors with p ∈ S, p ^ k.factorization p
      = (∏ p ∈ k.primeFactors with P p, p) *
        (∏ p ∈ k.primeFactors with P p, p ^ k.factorization p) *
        ∏ p ∈ k.primeFactors with ¬ P p, p := by ring
    _ ≤ (∏ p ∈ S with p.Prime, p) *
        (∏ p ∈ k.primeFactors with P p, p ^ k.factorization p) *
        ∏ p ∈ k.primeFactors with ¬ P p, p ^ k.factorization p := by gcongr
    _ = _ := by ring

end bounded_height_framework.squarefree_gap_density
