module
public import Proofs.radical_abc_bound
public import Mathlib.NumberTheory.Primorial

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem radical_bound_by_prime_power_valuation_height_bounds_5_3 : radical_bound_by_prime_power_valuation_height_bounds_5_2 := by
  intro m y _ hy
  calc radical_diophantine_approximation_height_bounds m = ∏ p ∈ m.primeFactors, p := rfl
    _ ≤ ∏ p ∈ Finset.range (y + 1) with p.Prime, p := by
        refine Finset.prod_le_prod_of_subset_of_one_le (fun p hp => ?_) fun p hp _ => ?_
        · have hp' := Nat.prime_of_mem_primeFactors hp
          exact Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2
            (hy p hp' (Nat.dvd_of_mem_primeFactors hp)), hp'⟩
        · exact (Finset.mem_filter.1 hp).2.one_le
    _ ≤ 4 ^ y := primorial_le_four_pow y

end valuation_height_bounds_4
