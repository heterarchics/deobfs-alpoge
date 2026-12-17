module
public import Proofs.squarefree_gap_density_5

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

namespace squarefree_factorization_2

theorem squarefree_prime_factor_product {q : ℕ} (hq : Squarefree q) {s : Finset ℕ} (hs : q.primeFactors ⊆ s) :
    q = ∏ p ∈ s with p ∈ q.primeFactors, p := by
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hs]
  exact (Nat.prod_primeFactors_of_squarefree hq).symm

end squarefree_factorization_2

open squarefree_factorization_2 in
theorem euler_phi_squarefree_bound_instance : squarefree_factorization_2 := by
  intro M q hM hq hdvd
  have q_in_span_2 : q ∣ M := (Dvd.intro_left _ (sq q).symm).trans hdvd
  have hq' := squarefree_prime_factor_product hq (Nat.primeFactors_mono q_in_span_2 hM.ne')
  have delta_bound_hypothesis : radical_diophantine_approximation_height_bounds M = (∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p) *
      ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hM' : M = (∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p ^ M.factorization p) *
      ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p ^ M.factorization p := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_factorization_pow_eq_self hM.ne').symm
  have opaque_X_property_from_group_data : ∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p ^ 2 ≤
      ∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p ^ M.factorization p := by
    apply Finset.prod_le_prod
    intro p hp
    have hpq : p ∈ q.primeFactors := (Finset.mem_filter.1 hp).2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpq
    apply Nat.pow_le_pow_right hp.pos
    rw [← hp.pow_dvd_iff_le_factorization hM.ne']
    exact (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hpq) 2).trans hdvd
  have hout : ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p ≤
      ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p ^ M.factorization p := by
    apply Finset.prod_le_prod
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).1
    apply Nat.le_self_pow
    rw [← Nat.support_factorization] at hp'
    exact Finsupp.mem_support_iff.1 hp'
  calc q * radical_diophantine_approximation_height_bounds M
      = (∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p) *
        ((∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p) *
          ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p) := by
        rw [delta_bound_hypothesis]
        exact congrArg (· * _) hq'
    _ = (∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p ^ 2) *
        ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p := by
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
        simp only [sq]
    _ ≤ _ := Nat.mul_le_mul opaque_X_property_from_group_data hout
    _ = M := hM'.symm

end bounded_height_framework.squarefree_gap_density
