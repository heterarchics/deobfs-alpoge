module
public import Proofs.abc_bounded_height_conjecture

@[expose] public section

namespace diophantine_approximation_height_bounds

def is_scalar_tower_map : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ is_scalar_tower_map h x

def growth_bound_prop_diophantine_approximation_height_bounds : Prop := ∀ n : ℕ, abc_inequality (1 / (n + 1)) (is_scalar_tower_map 10 (2 ^ 15 * (n + 2)) : ℕ)

def generalized_growth_bound_prop : Prop := ∀ d n : ℕ, cone_small_valuation d (1 / (n + 1)) (is_scalar_tower_map 9 (2 ^ (d + 14) * (n + 2)) : ℕ)

end diophantine_approximation_height_bounds
