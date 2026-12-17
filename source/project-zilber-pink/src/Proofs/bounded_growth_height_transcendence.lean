import Proofs.bounded_approximation_2
import Proofs.analytic_poly_growth_bounds
import Proofs.ackermann_valuation_transfer

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.trivial_iteration_bounds
open fast_growing_bounds_algebraic.K Filter Topology

theorem A_composition_law_bounded_growth_height_transcendence (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem linear_combination_of_evaluations : bounded_coefficient_growth := fun _ _ _ _ _ _ p0 p1 v analytic e =>
  ⟨fun h => (vanishing_of_matrix_power p0 p1 v analytic e 0 (by rw [h, map_one, pow_zero])).mono fun _ u => by simpa using u,
    fun h => (vanishing_of_matrix_power p0 p1 v analytic e 1 (by rw [h, pow_one])).mono fun _ u => by simpa using u⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem isolated_zero_multiplicity_bound {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {x} (b : growth_param_conditions R) (l : Fintype.card σ ≤ R) (h : complex_invariance R S) (s : S x)
    (i : ∀ᶠ y in 𝓝[≠] x, ¬ S y) : coordinate_integrality ℂ (A 5 R) x := fun j => by
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card σ) 0 := ⟨l⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound b) h).construct_H_from_e.comp
  have d : derivation_eval_structure (A 1 R) fun p : Unit × (σ → ℂ) => S p.2 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y, S y → (∀ i, ‖y i - p.2 i‖ ≤ ε) → y = p.2 := valuation_bound_implies_coverage b
  have c : to_lex_ordering ℝ (σ → ℂ) ≤ A 1 R := ackermann_bound_index_leq_A1 b _
  have r : triangular_group_structure ℝ (A 2 (A 1 R)) () x := ((holds_free_lattice_evaluation.tensor_ranking_instance_2_holds Unit _ _ ((sc_from_ack_two b).f_preserves_bound 1) (Nat.zero_le _) c _ d () () x ⟨s, punctured_nhbd_isolated_iff.1 i⟩).2 (by simpa only [punctured_nhbd_isolated_iff] using finsupp_of_tuple S)).1
  rw [A_composition_law_bounded_growth_height_transcendence] at r
  have t : coordinate_integrality ℝ (A 1 (A 3 R)) x := holds_free_lattice_evaluation.bounded_field_operations_property_holds.2.1 Unit _ _ ((sc_from_ack_two b).f_preserves_bound 3) (Nat.zero_le _) (c.trans ((sc_from_ack_two b).up (i := 1) (j := 3))) _ _ (·.elim) r
  rw [A_composition_law_bounded_growth_height_transcendence] at t
  exact A_composition_law_bounded_growth_height_transcendence 1 4 R ▸ (holds_free_lattice_evaluation.bounded_field_operations_property_holds.2.2 _ (x j.1) ((sc_from_ack_two b).f_preserves_bound 4)).2 fun k => t (j.1, k)
theorem lift_map_ring_equiv_compat : def_conjecture_hypothesis_coercions_4 := fun _ _ _ _ _ b l h s i j => tower_exp_and_integral_bounds.denominator_monotone (isolated_zero_multiplicity_bound b l h s i j) ((sc_from_ack_two b).up (i := 5) (j := 15))

end fast_growing_bounds_algebraic.irreducible_triple_structure.trivial_iteration_bounds
