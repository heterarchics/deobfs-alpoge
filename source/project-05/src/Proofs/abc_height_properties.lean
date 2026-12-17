module
public import Proofs.abc_bounded_height_conjecture
public import Proofs.height_lower_bound_framework

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds

def abc_approximation_property_def (K : ℕ → ℕ) : Prop := ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)

def height_lower_bound_property_def (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ q t : ℕ, 3 ≤ q → bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 q (1 / ((t : ℝ) + 1)) (T q t)

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
