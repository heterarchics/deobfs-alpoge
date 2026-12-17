module
public import Proofs.iterated_power_growth_bound

@[expose] public section

namespace diophantine_approximation_height_bounds

def forall_n_diophantine_condition_def : Prop := ∀ n : ℕ, abc_inequality (1 / (n + 1)) (sub_fin_succ 3 (10 ^ 6 * (n + 2)) : ℕ)

def forall_d_t_diophantine_condition_def : Prop := ∀ d t : ℕ, extended_graph_type d (1 / (t + 1)) (sub_fin_succ 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2)) : ℕ)

end diophantine_approximation_height_bounds
