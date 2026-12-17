module
public import Proofs.squarefree_number_gaps

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds

def binomial_product_bound (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (n : ℝ) ^ ((k : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
      (c k j : ℝ) * (radical_diophantine_approximation_height_bounds (∏ m ∈ Finset.Ioc n (n + k), m) : ℝ)

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
