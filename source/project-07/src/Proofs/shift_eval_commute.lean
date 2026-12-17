module
public import Proofs.hilbert_irreducibility_bivariate

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
open Polynomial

private theorem eval_eval_commutes (G : ℚ[X][X]) (c : ℚ[X]) (x : ℚ) :
    (G.eval c).eval x = G.eval₂ (evalRingHom x) (c.eval x) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | monomial n r => simp [eval₂_monomial]

theorem shift_eval_identity_conclusion : shift_eval_identity_bivariate_poly_degree_shift := by
  intro G a b x y
  have hφ : (evalRingHom x).comp (compRingHom (X + C a)) = evalRingHom (x + a) := by
    ext q <;> simp
  simp only [shift, evalEval, eval_comp, eval_add, eval_X, eval_C]
  rw [← C_add, eval_eval_commutes, eval_eval_commutes, eval_C, eval₂_map, hφ, eval_C]

end bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
