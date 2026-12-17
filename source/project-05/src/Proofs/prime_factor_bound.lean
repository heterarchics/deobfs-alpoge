module
public import Proofs.succ_coprime_definability

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem largest_prime_factor_bound {x b : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ b) :
    radical_diophantine_approximation_height_bounds x ≤ 4 ^ b := by
  classical
  calc radical_diophantine_approximation_height_bounds x = ∏ p ∈ x.primeFactors, p := rfl
    _ ≤ ∏ p ∈ Finset.range (b + 1) with p.Prime, p := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro p hp
          rw [Nat.mem_primeFactors] at hp
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le (h p hp.1 hp.2.1), hp.1⟩
        · intro p hp _
          exact (Finset.mem_filter.1 hp).2.one_lt.le
    _ = primorial b := rfl
    _ ≤ 4 ^ b := primorial_le_four_pow b

end valuation_height_bounds_4
