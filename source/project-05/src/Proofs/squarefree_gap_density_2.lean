module
public import Proofs.squarefree_gap_bounds_2

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

def periodic_filter_card : Prop :=
  ∀ (P : ℕ → Prop) (q : ℕ), 0 < q → (∀ m, P (m + q) ↔ P m) → ∀ N : ℕ,
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) - ({m : ℕ | m < q ∧ P m}.ncard : ℝ) / q * N| ≤
      2 * q

def pred_periodic_factorial_sq : Prop :=
  ∀ z g m : ℕ, minimal_squarefree_gap z g (m + z.factorial ^ 2) ↔ minimal_squarefree_gap z g m

def squarefree_count_approximation : Prop :=
  ∀ z g N : ℕ, 1 ≤ z → 1 ≤ g →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ first_squarefree_gap m = g}.ncard : ℝ) -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ minimal_squarefree_gap z g m}.ncard : ℝ)| ≤
      ((g : ℝ) + 1) * ((N : ℝ) / z + Real.sqrt (N + g))

def squarefree_gap_characterization : Prop := first_squarefree_gap_spec → inverse_squares_bounds → squarefree_count_approximation

def density_convergence : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∀ j N N' : ℕ, factorial_weighted_expression g j ≤ N → factorial_weighted_expression g j ≤ N' →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ first_squarefree_gap m = g}.ncard : ℝ) / N -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N' ∧ Squarefree m ∧ first_squarefree_gap m = g}.ncard : ℝ) / N'| ≤
      1 / ((j : ℝ) + 1)

def squarefree_density_bound : Prop :=
  periodic_filter_card → pred_periodic_factorial_sq → squarefree_count_approximation → density_convergence

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
