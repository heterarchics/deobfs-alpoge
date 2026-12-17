module
public import Proofs.squarefree_gap_bounds_2

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open Filter Topology

def convergence_with_error_bound (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∃ L : ℝ, Tendsto (power_sum_of_squarefree_gaps A) atTop (𝓝 L) ∧
    ∀ j N : ℕ, composite_arithmetic_expression c a j ≤ N → |power_sum_of_squarefree_gaps A N - L| ≤ 1 / ((j : ℝ) + 1)

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
