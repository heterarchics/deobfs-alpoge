module
public import Proofs.abc_height_properties
public import Proofs.radical_abc_bound

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4

def bound_from_K_equal_sums_powers_main (K : ℕ → ℕ) : ℕ := (K 9 + 1) ^ 14

def adjacent_special_pair_bounded_by_B (B : ℕ) : Prop :=
  ∀ n m : ℕ, def_squarefree n → def_kth_power_free 3 m → (m = n + 1 ∨ n = m + 1) → n ≤ B

def abc_power_bound_establishment : Prop :=
  ∀ K : ℕ, generalized_abc_linear (1 / 10) K → adjacent_special_pair_bounded_by_B ((K + 1) ^ 14)

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
