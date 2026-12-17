import Proofs.equiv_polynomial_axioms
import Proofs.polynomial_degree_bounds_3

set_option autoImplicit false

namespace ideal_saturation_main_theorems.E
open arithmetical_definability.analytic_predicate_morphism_closure zmod_two

theorem analytic_data_implies_ring_operations_closed : analytic_data → equiv_ring_operations_closed := fun f =>
  have K := f.tofull_closure_structure
  ⟨fun _ _ _ _ v => ⟨fun _ => variable_polynomials_well_defined K, fun _ => constant_polynomial_is_bounded K,
    fun _ _ a b => ⟨sum_of_well_defined_families K a b, mat_mul K a b, mat_sub K a b, fun _ => bounded_pow_bounded_polynomial_degree_and_closure K a, fun _ => approx_eq_base_case K v a⟩, fun _ _ => det_of_bounded_matrix_is_bounded K v f.more,
    fun _ _ _ _ t h => ⟨sum_of_bounded_is_bounded K v t h, product_of_bounded_is_bounded K v t h, fun _ => aeval_of_bounded_is_bounded K v t h, fun _ _ _ => bounded_sum_type_elim K v t h⟩⟩,
  fun _ _ _ _ t _ G n h => ⟨common_zero_set_is_bounded K (filtered_measure K n) t h, fun c hc =>
    bounded_sum_type_elim K (G' := fun a (u : (Fin (c a) → _) × (Fin (c a) → _)) => det_update_col_def (G a) u.1 u.2) (filtered_measure K n) t h (jacobian_determinant_is_bounded K (filtered_measure K n) h f.more hc)⟩⟩

end ideal_saturation_main_theorems.E
