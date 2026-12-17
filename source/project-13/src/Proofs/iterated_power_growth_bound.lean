import Proofs.abc_height_conjecture

section

namespace diophantine_approximation_height_bounds

def dense_subring_structure_construction : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ dense_subring_structure_construction h x

def growth_bound_prop_diophantine_approximation_height_bounds : Prop := ∀ n : ℕ, abc_conjecture_variant (1 / (n + 1)) (dense_subring_structure_construction 10 (2 ^ 15 * (n + 2)) : ℕ)

def generalized_growth_bound_prop : Prop := ∀ d n : ℕ, etale_point_data d (1 / (n + 1)) (dense_subring_structure_construction 9 (2 ^ (d + 14) * (n + 2)) : ℕ)

end diophantine_approximation_height_bounds
