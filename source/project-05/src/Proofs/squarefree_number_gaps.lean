module
public import Proofs.abc_conjecture_equivalences

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

noncomputable def nth_squarefree_number (n : ℕ) : ℕ := Nat.nth Squarefree n

noncomputable def squarefree_gap (n : ℕ) : ℕ := nth_squarefree_number (n + 1) - nth_squarefree_number n

noncomputable def power_sum_of_squarefree_gaps (A : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (Nat.count Squarefree (N + 1)), (squarefree_gap n : ℝ) ^ A) / N

def high_multiplicity_part_2 (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors with 2 ≤ m.factorization p, p ^ m.factorization p

def product_over_prime_subset (S : Finset ℕ) (m : ℕ) : ℕ := ∏ p ∈ S with p.Prime, p ^ m.factorization p

def neighbor_of_five_residue (p : ℕ) : ℕ := if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1

end bounded_height_framework.squarefree_gap_density
