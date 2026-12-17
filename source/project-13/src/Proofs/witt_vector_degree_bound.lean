import Proofs.effective_degree_bound
import Proofs.witt_vector_approximation_5

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
open bounded_height_framework.height_bound_framework bounded_height_framework.height_bound_framework.witt_approximation_core

def def_witt_vector_height_bounds_3 (B : ℕ → ℕ) (q n : ℕ) : ℕ :=
  effective_degree_bound B (shifted_composite_expr q) (power_of_4_minus_one q) (exponent_bound_formula_witt_approximation_core q) q n

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
