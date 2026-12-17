import Proofs.symmetric_matrix_coefficient_param
import Proofs.moderate_growth_theta
import Proofs.symmetric_analytic_derivatives

set_option autoImplicit false
noncomputable section
namespace good_triples_height.C.coefficient_integral_formula
open matrix_quadratic_form_bounds Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (positive_definite_endomorphism)
open approximation_growth_bounds.P (congruent_mod_n int_weight_to_lie)
open theta_series_lie_algebra (delta_i twist_unit)
variable {g r : ℕ}

theorem term {T : triplet_structure (g + r)} (h : T.IsSymm) {u a b : congruent_mod_n (g + r)} {x y y' : congruent_mod_n g} {m : congruent_mod_n r}
    (hx : ∀ i, u (Fin.castAdd r i) = x i) (hm : ∀ j, u (Fin.natAdd g j) = m j) (ha : ∀ i, a (Fin.castAdd r i) = -y' i)
    (hb : ∀ i, b (Fin.castAdd r i) = y i) (h0 : ∀ j, b (Fin.natAdd g j) = 0) :
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2) = ex (m ⬝ᵥ bound_n_H T *ᵥ m / 2) *
      (int_weight_to_lie ((2 * Real.pi * I) • twist_unit T *ᵥ m) x * ex (x ⬝ᵥ delta_i T *ᵥ x / 2 + x ⬝ᵥ y + y' ⬝ᵥ y / 2)) := by
  have : ∑ j, m j * ∑ i, T (Fin.natAdd g j) (Fin.castAdd r i) * x i =
      ∑ i, x i * ∑ j, T (Fin.castAdd r i) (Fin.natAdd g j) * m j := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.apply]; ring
  simp only [int_weight_to_lie, ex, ← exp_add, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, mulVec, Fin.sum_univ_add, hx, hm, ha, hb, h0, mul_add, Finset.sum_add_distrib, this, delta_i, twist_unit, bound_n_H,
    submatrix_apply, mul_zero, Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib]
  ring

theorem coe : coefficient_integral_formula := by
  intro g r M T k h
  rw [approximation_growth_bounds.P.M.tsum_expansion, ← tsum_mul_left, approximation_growth_bounds.P.sym_is_symm_inv (show (delta_i T)ᵀ = delta_i T from h.submatrix _), theta_series_lie_algebra.co, theta_series_lie_algebra.filtration_matroid]
  refine tsum_congr fun n => ?_
  dsimp only [positive_definite_endomorphism]
  refine term h (fun i => ?_) (fun j => ?_) (fun i => ?_) (fun i => ?_) fun j => ?_
  · simp [sub_eq_add_neg]
  · rcases k with ⟨_ | p, c⟩
    · simp [map_submodule_by_linear]
    · simp only [map_submodule_by_linear, Sum.elim_inr, Fin.addCases_right, Option.elim]
      split_ifs <;> simp
  all_goals simp

end good_triples_height.C.coefficient_integral_formula
