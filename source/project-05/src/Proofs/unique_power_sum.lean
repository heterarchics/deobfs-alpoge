module
public import Proofs.squarefree_number_gaps
public import Proofs.power_sum_injectivity

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

def unique_sum_of_powers_squarefree_gap_density : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def implies_unique_sum_of_powers : Prop := power_sum_multiset_injectivity → unique_sum_of_powers_squarefree_gap_density

end bounded_height_framework.squarefree_gap_density
