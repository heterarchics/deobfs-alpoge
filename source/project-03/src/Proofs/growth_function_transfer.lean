module
public import Proofs.pderiv_bound_preservation
public import Proofs.polynomial_degree_evaluation
public import Proofs.jacobian_nonsingular_product
public import Proofs.iterated_growth_bounds_2
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace valuation_height_bounds_3.matrix_filtration_data
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

theorem growth_function_transfer {G G' : ℕ → ℕ} (h : level_relation 1 G G') :
    ((auxiliary_height_bound_multivariable G fun g d => G (g + d)) → unconditional_height_bound_implicit_height_bound_framework G') ∧ (height_bound_multivariable G G → degree_constrained_height_bound G') :=
  module_main_result_implicit_height_bound_framework growth_hierarchy_axioms_holds variable_elimination_step_holds multiple_solution_extension_main main_theorem_product_formula_combination G G' h

end valuation_height_bounds_3.matrix_filtration_data
