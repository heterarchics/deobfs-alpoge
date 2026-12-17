module
public import Proofs.witt_matrix_existence

@[expose] public section

namespace bounded_height_framework.height_bound_framework.witt_approximation_core

def nat_succ_pow_bound : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ offset_q_plus_four q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((offset_q_plus_four q + 1) * 2) ≤ 2 ^ linear_expr_3q_plus_16 q

def primitive_recursive_bound : Prop := ∀ q : ℕ, Computable (half_power_of_two q) ∧ Computable (bound_l q)

end bounded_height_framework.height_bound_framework.witt_approximation_core
