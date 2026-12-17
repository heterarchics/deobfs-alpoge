import Proofs.structural_tower_condition
import Proofs.vanishing_bound_witnesses

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 3000
namespace fast_growing_bounds_algebraic.galois_descent_iterated_bounds
open almost_complex_lattice_automorphic

theorem condition_implies_galois_descent_iterated_bounds {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} {n R : ℕ} (h : exists_bounded_solution_with_divisibility S D n R) : quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation S D n R := by
  obtain ⟨c, l, r, z, hz, -⟩ := h
  refine ⟨c, l, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ h_stabilizer_15 => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ h_stabilizer_15; ⟨s, 𝔇, h5⟩, h4⟩
theorem iterated_ackermann_bound_galois_descent_iterated_bounds {R : ℕ} (b : growth_param_conditions R) : (ack 6)^[T.tower_10_pow_100 8] R ≤ ack 8 R := by
  have t : ∀ c, (ack 6)^[c] R ≤ ack 7 (R + c) := fun c => by
    induction c with
    | zero => exact (lt_ack_right 7 R).le
    | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right 6 h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := R) (by unfold growth_param_conditions at b; omega)
  have p : T.tower_10_pow_100 8 ≤ 2 ^ r := le_trans (by norm_num [T.tower_10_pow_100]) (Nat.pow_le_pow_right two_pos (show 2700 ≤ r by unfold growth_param_conditions at b; omega))
  have q := @Nat.lt_two_pow_self r
  rw [ack_succ_succ]
  refine (t _).trans (ack_mono_right 7 (le_trans ?_ (ack_mono_left r (show 3 ≤ 7 + 1 by decide))))
  generalize T.tower_10_pow_100 8 = x at p
  show _ ≤ ack 3 r
  rw [ack_three, pow_add]; omega
theorem index_type_constructor (ty : lie_adjugation_intertwining.eigenspace_decomposition_condition) (el : lie_adjugation_intertwining.main_claim_30) (map_preserves_matrix : E.nilpotent_exp_approximation) (field_descent_valuation_3 : F.field_descent_valuation) (aut : matrix_quadratic_form_bounds.F.structural_axioms) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (up : lie_adjugation_intertwining.vanishing_order_growth) (theta_specialization : lie_adjugation_intertwining.modular_forms_axiom)
    (fr : h_injectivity_bound) {F : ℕ → ℕ} (g : fast_growing_structure F) (ackermann_8_realization : ∀ R, ack 8 R ≤ F R) {S : zeta_measure_structure} {D D' : data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (cr : matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D) (a : h_structure D R) (b : h_structure D' R)
    (coefficient_true_branch : ∀ n R', R ≤ R' → D.n ≤ n → n ≤ R' → quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation S D n (F R')) :
    ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → exists_le_witness (iterate_99 F R') (indexed_implication_via_conjunction D D' n j) := by
  let _ : T.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
  let _ : T.has_bound_predicate data_bundle_almost_complex_lattice_automorphic := ⟨fun X => .of_exists_and_bound (h_structure X)⟩
  have : X.h_structure := ⟨fun X R (h : ∃ r ≤ R, h_structure X r) => h.elim fun _ h => ⟨h.2.sz.1.trans h.1, fun i j k =>
    (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 ((h.2.sz.2 i j k).trans h.1))⟩⟩
  have e : ∀ R', R ≤ R' → T.integral_matrix (T.tower_10_pow_100 8) R' ≤ F R' := fun R' l => (iterated_ackermann_bound_galois_descent_iterated_bounds (le_trans a.tower_one_lower_bound l)).trans (ackermann_8_realization R')
  have i : ∀ x, x ≤ F x := fun x => (lt_ack_right 8 x).le.trans (ackermann_8_realization x)
  obtain ⟨c₁, l, h⟩ := (weight_decomposition_proximity.opaque_structural_tower_condition ty (fun X => .of_exists_and_bound (el X) fun R (h : ∃ r ≤ R, h_structure X r) => h.elim fun _ h =>
      h.2.adjoin_computation_bound_from_galois.imp fun _ x => ⟨x.1.trans (h.1.trans (T.bound_A_monotone _ _)), x.2⟩)
    (weight_decomposition_proximity.Ab.smoothness_transfer_to_T_property cn up theta_specialization fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), (fr n).2.2.2.2 s⟩) map_preserves_matrix field_descent_valuation_3 aut S
    D D' cr).bound_witness (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  obtain ⟨c, k, r, z, w⟩ := coefficient_true_branch (max D.n c₁) (F R) (i R) (le_max_left _ _) (max_le (a.sz.1.trans (i R)) (le_trans l (e R le_rfl)))
  obtain ⟨n, l, h⟩ := (h c r z fun D ι Y M s k => w D ι Y M s (k.trans (le_max_right _ _))).bound_witness (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  refine ⟨n, le_trans l (e R le_rfl), fun j R' p q => ?_⟩
  have u := (i R').trans (i _)
  exact ((h j).bound_witness (R := F (F R')) ⟨⟨⟨⟨R, p.trans u, a⟩, R, p.trans u, b⟩, k.trans (g.mono (g.mono p))⟩, q.trans u⟩).imp fun c x =>
    ⟨le_trans x.1 ((e _ (p.trans u)).trans (Function.monotone_iterate_of_id_le i (by decide : 3 ≤ 99) R')), x.2⟩
end fast_growing_bounds_algebraic.galois_descent_iterated_bounds
