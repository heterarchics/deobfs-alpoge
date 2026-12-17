module
public import Proofs.witt_vector_approximation_2
public import Proofs.submodule_height_bound_step

@[expose] public section

namespace bounded_height_framework.height_bound_framework.witt_approximation_core

theorem auxiliary_conclusion (hA : inductive_step_witt_approximation_core) (hC : inductive_step_prop)
    (h_intro_54 : ∀ q l : ℕ, matrix_witt_vector_existence_property 2 q (composite_expr_plus_2linear q) (half_power_of_two q l) l)
    (h_e_three : ∀ S N : ℕ, auxiliary_homogeneous_polynomial_existence S N ((fun N : ℕ => (N + 1) * N)^[S] N)) (q : ℕ) :
    uniform_existence_property q (shifted_composite_expr q) (half_power_of_two q) (bound_l q) := fun l =>
  hC q (composite_expr_plus_2linear q + 2) (half_power_of_two q l) l (bound_l q l) (hA q (composite_expr_plus_2linear q) (half_power_of_two q l) l (h_intro_54 q l))
    (h_e_three _ _)

end bounded_height_framework.height_bound_framework.witt_approximation_core
