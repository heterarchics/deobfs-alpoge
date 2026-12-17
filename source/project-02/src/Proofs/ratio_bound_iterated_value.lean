module
public import Proofs.iterated_bound_approximation
public import Proofs.approximation_transfer_bounds
public import Proofs.derivation_bound_propagation

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace geometric_setup_linear_recurrence_and_polynomial_bounds

variable {g d c : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J : ℝ} {e : Fin (basis_count_formula g d) → X.K}
  {la : Fin 3 → Fin (basis_count_formula g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}
variable (hG : good_function_structure_probabilistic_independence_bounds G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.bounded_generation_structure J e)
  (hE : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la E)
include hG hg hgb hd hc he hE

theorem good_polynomial_condition_diophantine_approximation_bounds_5.ratio_bound_with_iterated_bound {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (basis_count_formula g d) → Fin (c' + 1)) :
    approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 100] b)
      (dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) / dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la))) := by
  have h_trans_3 := hG.up (hE.size_bound_iterated_map hG hg hgb hd hc he) (show i + 30 ≤ i + 74 by omega)
  exact hE.poly_c_g_satisfies_condition.derivation_iterated_bound hG h_trans_3 (dual_derivation X.F X.x)
    (hE.relation_holds_for_first_component hG hg hgb hd hc he hc' la')

end geometric_setup_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
