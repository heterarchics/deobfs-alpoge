module
public import Proofs.homogenized_polynomial_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial NumberField

theorem homogenized_evaluation_formula_result : homogenized_evaluation_formula := by
  intro g a b
  simp only [bounded_height_framework.height_bound_framework.eval_two_var_poly, row_add_scaled, valuation_height_bounds_4.homogenized_polynomial_value, MvPolynomial.eval_mul,
    MvPolynomial.eval_X, map_sum, MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  rfl

end bounded_height_framework.squarefree_value_density_3
