module
public import Proofs.squarefree_number_gaps

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

def factorial_partition_gap_property : Prop :=
  ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card →
    ∏ a ∈ s, a = Nat.factorial n → ∃ a ∈ s, ∃ b ∈ s, a + m < b

def finite_factorial_solutions_implies_partition_gap : Prop := finite_polynomial_factorial_solutions → factorial_partition_gap_property

end bounded_height_framework.squarefree_gap_density
