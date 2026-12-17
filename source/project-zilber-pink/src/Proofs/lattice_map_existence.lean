import Proofs.bounded_lattice_embedding
import Proofs.subvariety_transcendence

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.inverse_square_sum_bounds
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence fast_growing_bounds_algebraic fast_growing_bounds_algebraic.K
open fast_growing_bounds_algebraic.diophantine_approximation_and_covering (monotone_in_rank_bound valuation_bound_monotone_in_radius)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : data_bundle_almost_complex_lattice_automorphic}
theorem pack_struct_constructor (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_cp_log_q_bound : matrix_quadratic_form_bounds.analytic_coordinate_subalgebra) (pt : automorphic_forms_lie_algebra.hodge_locus_property) (on : automorphic_forms_lie_algebra.local_trivialization_exists) {k : ℕ} (l : k ≤ R) (s : growth_param_conditions R) :
    ∃ (G : data_bundle_almost_complex_lattice_automorphic) (ρ : vec_2 G.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.matrix_over k ℚ) (π : _), is_valid_representation_pair G ρ π ∧ bounded_integral_element_bounded_integrality G (A 74 R) ∧ ∀ i, neighborhood_structure (A 74 R) (ρ (Pi.single i 1)) := by
  obtain ⟨n, n1, L, b, h, bound_iterated, c1⟩ := def_family_of_subgroups.exists_bounded_lattice_with_entries k
  obtain ⟨y, m, π, t⟩ := def_family_of_subgroups.exists_rational_lattice_embedding l1 choice_cp_log_q_bound pt on h
  have : sc_reaches_class (sc_from_ack_two s) k 0 := ⟨l⟩
  obtain ⟨T, t0, t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ : ∃ T, growth_param_conditions T ∧ (k + k) * (k + k) ≤ T ∧ 2 * (k + k) ^ 4 ≤ T ∧ k + k ≤ T ∧ A 65 T ≤ A 74 R :=
    ⟨(sc_from_ack_two s).tower_10_pow_100 9, (sc_from_ack_two s).f_preserves_bound 9, count_in_set (sc_from_ack_two s) _ 9, count_in_set (sc_from_ack_two s) _ 9, count_in_set (sc_from_ack_two s) _ 9, (Function.iterate_add_apply (ack 6) 65 9 R).ge⟩
  have c : ∀ {x : ℤ} {Z : ℕ}, x.natAbs ≤ Z → |x| ≤ Z := fun h => (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 h)
  obtain ⟨z, o, a⟩ := diophantine_approximation_and_covering.inverse_square_sum_bounds.existence_of_dense_element ⟨n, L, y, m⟩ t0 ⟨n1.trans t1, fun i j l => c ((c1 i j l).trans t2)⟩
  replace a := valuation_bound_monotone_in_radius a opaque_implication_3
  replace opaque_implication_3 := (P.bound_A_monotone 65 T).trans opaque_implication_3
  generalize A 74 R = Z at *
  exact ⟨⟨n, L, z, X_mem_domain_of_L o⟩, def_family_of_subgroups.threshold_count ℚ b, π, ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, (congrArg (Set.BijOn π _) (on_X_is_X o)).mpr t.2.2.2.2.1, t.2.2.2.2.2⟩,
    ⟨t0.trans opaque_implication_3, ⟨n1.trans (t1.trans opaque_implication_3), fun i j l => c ((c1 i j l).trans (t2.trans opaque_implication_3))⟩, a⟩, fun i p q =>
      (congrArg (vanishing_ideal_cone_geometry Z) (congrFun₂ (def_family_of_subgroups.eval_single_eq_coeff i) p q)).mpr (tower_exp_and_integral_bounds.alpha_k_is_integer (c ((bound_iterated i p q).trans (sum_bounded_by_next_growth.trans opaque_implication_3))) (P.iterate_R_ge_two (t0.trans opaque_implication_3)))⟩
end diophantine_approximation_bounds_7.inverse_square_sum_bounds
