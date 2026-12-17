import Proofs.equiv_polynomial_axioms
import Proofs.computable_primrec_bounds
set_option autoImplicit false

noncomputable section
open arithmetical_definability.construction_data_bounded_families_cusp_forms MvPolynomial
namespace ideal_saturation_main_theorems.E
def primitive_recursive_encoding_bounds.mk (v : ℕ → ℕ) (t : ℕ → ℂ) : enriched_data := ⟨v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, fun j => mv_poly_from_option_function fun w => primitive_recursive_encoding_bounds.decode_index (v 0) (v 1) (v 2) (v 8) t (.inl (j, w)),
  fun i => primitive_recursive_encoding_bounds.decode_index (v 0) (v 1) (v 2) (v 8) t (.inr (.inl i)), fun i j => primitive_recursive_encoding_bounds.decode_index (v 0) (v 1) (v 2) (v 8) t (.inr (.inr (i, j)))⟩
open primitive_recursive_encoding_bounds in
theorem analytic_data_implies_primitive_recursive_height_bound : analytic_data → computable_fin_encoding := by
  intro f P predicate_pullback_morphism co E hE
  obtain ⟨L⟩ := f.log
  obtain ⟨G, cG, h⟩ := main_computable_bound_theorem L f.tofull_closure_structure f.bounded_minimization_computable_bounded_minimization (fun v t => P (mk v t)) (fun Γ v k E ratio_le_sum_cross hk hE =>
    have q := alg_hom_surjective_lift f.tofull_closure_structure Γ (v · 0) (v · 1) (v · 2) (v · 8) (ratio_le_sum_cross 0) (ratio_le_sum_cross 2)
    predicate_pullback_morphism Γ (fun a => mk (v a) (Γ.arr a)) k (ratio_le_sum_cross 1) (ratio_le_sum_cross 2) (ratio_le_sum_cross 3) (ratio_le_sum_cross 4) (ratio_le_sum_cross 5) (ratio_le_sum_cross 6) (ratio_le_sum_cross 7) (ratio_le_sum_cross 8) hk q.1 q.2.1 q.2.2 E hE) (fun v t => co _) hE 9
  refine ⟨G, cG, fun σ ⟨s, N, n, d, a, b, e, T, F, y, g⟩ ⟨l, dg⟩ => ?_⟩
  dsimp only at l dg
  obtain ⟨v, q, k⟩ := h σ (fun i => [σ, s, N, n, d, a, b, e, T].getD i 0) fun i => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> omega
  have e0 : v 0 = σ := q 0 (by omega)
  have e1 : v 1 = s := q 1 (by omega)
  have e2 : v 2 = N := q 2 (by omega)
  have phi_preserves_sum_condition : v 3 = n := q 3 (by omega)
  have bounded_rational_projection_from_linear_map : v 4 = d := q 4 (by omega)
  have bounded_height_and_index_main_implication : v 5 = a := q 5 (by omega)
  have nonzero_weight_existence_main_implication_chains_2 : v 6 = b := q 6 (by omega)
  have h_weight_3 : v 7 = e := q 7 (by omega)
  have opaque_ten_hypothesis_implication_chain : v 8 = T := q 8 (by omega)
  clear q l
  subst e0 e1 e2 phi_preserves_sum_condition bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2 h_weight_3 opaque_ten_hypothesis_implication_chain
  obtain ⟨t, rfl, rfl, rfl⟩ := mvpoly_eq_sum_monomials_from_support L f.tofull_closure_structure F dg y g
  exact k t
end ideal_saturation_main_theorems.E
