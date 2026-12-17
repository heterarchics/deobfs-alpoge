module
public import Proofs.witt_vector_approximation_5
public import Proofs.operator_submodule_decomposition

@[expose] public section

namespace bounded_height_framework.height_bound_framework.witt_approximation_core

theorem diophantine_approximation_consequence (hA : inductive_step_witt_approximation_core) (hC : real_quadratic_bound)
    (h_intro_73 : ∀ q l : ℕ, matrix_witt_vector_existence_property 2 q (composite_expr_plus_2linear q) (half_power_of_two q l) l)
    (h_e_three : ∀ m N : ℕ, 2 * m + 3 ≤ N → homogeneous_factor_existence_property m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    uniform_existence_property q (shifted_composite_expr q) (half_power_of_two q) (bound_l q) := fun l =>
  hC q (composite_expr_plus_2linear q + 2) (half_power_of_two q l) l (bound_l q l) (hA q (composite_expr_plus_2linear q) (half_power_of_two q l) l (h_intro_73 q l))
    (h_e_three _ _ (by nlinarith [Nat.zero_le ((half_power_of_two q l + 1) ^ 2 * (l + composite_expr_plus_2linear q))]))

end bounded_height_framework.height_bound_framework.witt_approximation_core
