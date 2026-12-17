module
public import Proofs.iterated_power_growth_bound

@[expose] public section

namespace diophantine_approximation_height_bounds

def one_over_n_plus_one_property_with_bound : Prop := ∀ n : ℕ, abc_inequality (1 / (n + 1)) (sub_fin_succ 4 (2 * 10 ^ 5 * (n + 2)) : ℕ)

def d_over_t_plus_one_property_with_bound : Prop := ∀ d t : ℕ, extended_graph_type d (1 / (t + 1)) (sub_fin_succ 3 (10 ^ 5 * 2 ^ d * (t + 2)) : ℕ)

end diophantine_approximation_height_bounds
