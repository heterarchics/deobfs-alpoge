module
public import Proofs.coprime_factorization_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

theorem radical_zero_when_primes_in_finset {S : Finset ℕ} {m : ℤ}
    (h : ∀ l : ℕ, l.Prime → l ∣ m.natAbs → l ∈ S) : remaining_log_contribution S m = 0 := by
  unfold remaining_log_contribution
  have hE : m.natAbs.primeFactors \ S = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro l hl
    exact h l (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl)
  rw [hE, Finset.sum_empty]

theorem coverage_implies_main_result : coverage_implies_main := by
  intro adm C hC n d t hn hd κ hκ F hF S hS x y hxy hm cubic_diophantine_bound_for_helper_fn
  by_cases hlt : Real.log (max_abs_int_pair x y) < (C n d t : ℝ) * (1 + Real.log (continuity_law_structure F))
  · exact Or.inl hlt
  · right
    have hB := hC n d t hn hd κ hκ F hF S hS x y hxy hm (not_lt.mp hlt)
    rw [radical_zero_when_primes_in_finset cubic_diophantine_bound_for_helper_fn, zero_add] at hB
    exact hB

end bounded_height_framework.diophantine_approximation_bounds_2
