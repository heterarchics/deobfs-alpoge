module
public import Proofs.squarefree_gap_count
public import Proofs.squarefree_gap_density_2

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open Filter Topology

def radical_bounded_by_identity : Prop := ∀ m : ℕ, 1 ≤ m → 1 ≤ first_squarefree_gap m ∧ first_squarefree_gap m ≤ m

def implies_radical_bounded : Prop := squarefree_run_length_bound_squarefree_gap_density_2 → radical_bounded_by_identity

def sum_decomposition_identity_equal_sums_powers_main : Prop :=
  ∀ (A : ℝ) (G N : ℕ),
    power_sum_of_squarefree_gaps A N =
      (∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
          ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ first_squarefree_gap m = g}.ncard : ℝ)) / N +
        (∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < first_squarefree_gap m, (first_squarefree_gap m : ℝ) ^ A) / N

def implies_sum_decomposition : Prop := squarefree_infinity → radical_bounded_by_identity → sum_decomposition_identity_equal_sums_powers_main

def tail_sum_bound_equal_sums_powers_main (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ G N : ℕ, 1 ≤ G →
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < first_squarefree_gap m, (first_squarefree_gap m : ℝ) ^ A ≤
      (cubic_form_sq_plus_one c (a + 2) : ℝ) ^ (a + 1) +
        2 ^ (a + 3) * (2 * (exponential_bound_k_equal_sums_powers_main (a + 2) : ℝ)) * N / G

def squarefree_gap_bounds : Prop :=
  ∀ c : ℕ → ℕ → ℕ, squarefree_count_global_bound c → first_squarefree_gap_spec → radical_bounded_by_identity → reciprocal_sq_tail_bound →
    tail_sum_bound_equal_sums_powers_main c

def cauchy_type_approximation (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ j N N' : ℕ, composite_arithmetic_expression c a j ≤ N →
    composite_arithmetic_expression c a j ≤ N' → |power_sum_of_squarefree_gaps A N - power_sum_of_squarefree_gaps A N'| ≤ 1 / ((j : ℝ) + 1)

def weighted_sum_bounds_2 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, sum_decomposition_identity_equal_sums_powers_main → tail_sum_bound_equal_sums_powers_main c → density_convergence → cauchy_type_approximation c

def cauchy_sequence_converges_equal_sums_powers_main : Prop :=
  ∀ (u : ℕ → ℝ) (M : ℕ → ℕ),
    (∀ j N N' : ℕ, M j ≤ N → M j ≤ N' → |u N - u N'| ≤ 1 / ((j : ℝ) + 1)) →
      ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ ∀ j N : ℕ, M j ≤ N → |u N - L| ≤ 1 / ((j : ℝ) + 1)

def computable_curry_preserves_computability_equal_sums_powers_main_2 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, Computable₂ c → Computable₂ (composite_arithmetic_expression c)

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
