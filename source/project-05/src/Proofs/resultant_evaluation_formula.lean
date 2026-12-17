module
public import Proofs.resultant_separability

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

theorem resultant_evaluation_formula_squarefree_value_density_3_3 : resultant_evaluation_formula_squarefree_value_density_3_2 := by
  intro f S m
  simp [prod_nu_pow, Polynomial.eval_prod, Polynomial.eval_comp]

end bounded_height_framework.squarefree_value_density_3
