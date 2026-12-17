import Proofs.diophantine_join_analytic_bounds
import Proofs.lattice_map_existence
import Proofs.adjoint_coprime_matrix
import Proofs.divisor_join_bound
import Proofs.diophantine_approx_bound_4

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.inverse_square_sum_bounds
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic fast_growing_bounds_algebraic.K
variable {F : ℕ → ℕ} (g : fast_growing_structure F)
include g
theorem property_holds_lattice_existence_and_adjoint_action_bounds_2 (pd : transfer_structure_congruence.matrix_entries_are_polynomials_of_degree_le) : pairing_property (iterate_99 F) := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, diophantine_approximation_and_covering.monotone_in_rank_bound (coprime_diagonal_matrix_property h a b) (count_in_set (sc_from_growth g a.1) (R + R) 99)⟩
theorem from_y (pd : transfer_structure_congruence.matrix_entries_are_polynomials_of_degree_le) (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_cp_log_q_bound : matrix_quadratic_form_bounds.analytic_coordinate_subalgebra) (pt : automorphic_forms_lie_algebra.hodge_locus_property) (on : automorphic_forms_lie_algebra.local_trivialization_exists) : basis_extension_statement (iterate_99 F) := fun _ D R l s => by
  obtain ⟨G, ρ, π, t, v, h⟩ := pack_struct_constructor l1 choice_cp_log_q_bound pt on l s.1
  obtain ⟨E, e, p⟩ := pd G D
  have w : A 74 R + A 74 R ≤ iterate_99 F R := (count_in_set (sc_from_ack_two s.1) ((sc_from_ack_two s.1).tower_10_pow_100 74 + (sc_from_ack_two s.1).tower_10_pow_100 74) 75).trans (infl_bound_via_A g (n := 99) (by omega) R)
  have u := diophantine_approximation_and_covering.monotone_in_rank_bound s (P.bound_A_monotone 74 R)
  have o := le_of_add_le_left w
  exact ⟨⟨D, G, E, ρ, π, e, t, p⟩, rfl, diophantine_approximation_and_covering.monotone_in_rank_bound u o, diophantine_approximation_and_covering.monotone_in_rank_bound v o, diophantine_approximation_and_covering.monotone_in_rank_bound (coprime_diagonal_matrix_property p v u) w, fun i => diophantine_approximation_and_covering.square_upper_bound (h i) o⟩
theorem property_holds_lattice_existence_and_adjoint_action_bounds_4 (submatrix_2 : approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) (red : fast_growing_bounds_algebraic.self_referential_property F) : diophantine_join_bound (iterate_99 F) := fun D R s _ _ _ u v w ⟨_, a, d⟩ ⟨_, b, e⟩ =>
  let ⟨_, c, h⟩ := submatrix_2 D R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  join_divisor_bound g c (fun U X k => (h U X k).1) red s u v w a d b e
end diophantine_approximation_bounds_7.inverse_square_sum_bounds
