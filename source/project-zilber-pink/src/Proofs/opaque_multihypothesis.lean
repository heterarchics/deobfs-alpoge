import Proofs.galois_descent_iteration
import Proofs.galois_descent_iterated_bounds_2
import Proofs.ackermann_vanishing_realization

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.galois_descent_iterated_bounds
open almost_complex_lattice_automorphic J
theorem opaque_multihypothesis_conclusion {F : ℕ → ℕ} {S : zeta_measure_structure} (ty : lie_adjugation_intertwining.eigenspace_decomposition_condition) (el : lie_adjugation_intertwining.main_claim_30) (map_preserves_matrix : E.nilpotent_exp_approximation) (field_descent_valuation_3 : almost_complex_lattice_automorphic.F.field_descent_valuation) (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (ul : lie_adjugation_intertwining.vanishing_order_growth)
    (theta_specialization : lie_adjugation_intertwining.modular_forms_axiom) (fr : h_injectivity_bound) (g : fast_growing_structure F) (ackermann_8_realization : J.eight_dim_index F) (mk_derivative_from_leibniz : combined_property_def F) (ws : X.exists_bounded_solution_with_divisibility F S) : bounded_existence_property_galois_descent_iterated_bounds (iterate_99 (iterate_99 F)) := fun D D' R c c' => by
  obtain ⟨n, l, h⟩ := index_type_constructor ty el map_preserves_matrix field_descent_valuation_3 property_N cn ul theta_specialization fr g ackermann_8_realization c.exists_witness_bounded_search_witness (mk_derivative_from_leibniz D R _ (cast_to_complex c) le_rfl).1 (mk_derivative_from_leibniz D' R _ (cast_to_complex c') le_rfl).1
    fun n R' a b d => (ws D n R' (c.mono ((infl_le_one_step g R).trans a)) b d).coefficient_true_branch
  exact ⟨n, l.trans ((polynomial_evaluation_step g R 2 99).trans (operator_increases_value (g_implies_g_iterated g) R)), fun j R' a b => (h j _ (g.mono a) (b.trans (infl_le_one_step g R'))).up
    (((g_implies_g_iterated g).mono (operator_increases_value g R')).trans (polynomial_evaluation_step (g_implies_g_iterated g) R' 2 99))⟩
end fast_growing_bounds_algebraic.galois_descent_iterated_bounds
