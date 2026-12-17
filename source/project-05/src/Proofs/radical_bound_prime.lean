module
public import Proofs.factorial_shift_bounds_2

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

theorem bound_by_four_pow : radical_upper_bound_by_four_to_omega := by
  intro m
  have hsub : m.primeFactors ⊆ (Finset.range (largest_prime_factor m + 1)).filter Nat.Prime := by
    intro p hp
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), Nat.prime_of_mem_primeFactors hp⟩
    exact Finset.le_sup (f := id) hp
  calc radical_diophantine_approximation_height_bounds m = ∏ p ∈ m.primeFactors, p := rfl
    _ ≤ ∏ p ∈ (Finset.range (largest_prime_factor m + 1)).filter Nat.Prime, p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => (Finset.mem_filter.1 hp).2.one_le
    _ = primorial (largest_prime_factor m) := rfl
    _ ≤ 4 ^ largest_prime_factor m := primorial_le_four_pow _

end bounded_height_framework.squarefree_gap_density
