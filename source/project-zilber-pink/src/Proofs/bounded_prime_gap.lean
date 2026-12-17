import Mathlib
import Proofs.galois_fixed_integrality
import Proofs.bounded_complex_properties_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
open Polynomial

theorem predicate_monotone_in_radius_automorphism_fixed_points_and_prime_gaps {R R' : ℕ} (l : R ≤ R') {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : vanishing_ideal_cone_geometry R' z := by
  obtain ⟨P, p0, d, c, e⟩ := h
  exact ⟨P, p0, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩

theorem bound_a1_le_a9 (R : ℕ) : A 1 R ≤ A 9 R := by
  have h : id ≤ ack 6 := fun x => (lt_ack_right 6 x).le
  have := Function.id_le_iterate_of_id_le h 8 (A 1 R)
  simpa [A, ← Function.iterate_add_apply] using this

theorem bounded_prime_gap_conjecture_holds : bounded_prime_gap_conjecture := by
  intro R a b hR ha hb
  obtain ⟨-, -, ζ, hζ, -, -, hq, -⟩ := fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.pair_action_identity R {a, b} hR (by
    rintro z (rfl | rfl)
    · exact ha
    · simpa using hb)
  refine ⟨ζ, predicate_monotone_in_radius_automorphism_fixed_points_and_prime_gaps (bound_a1_le_a9 R) hζ, fun σ hσ => ?_⟩
  have fix : ∀ z ∈ ({a, b} : Set ℂ), σ z = z := fun z m => by
    obtain ⟨q, -, -, e⟩ := hq z m
    rw [← e, almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit.aeval_eigenvalue_map σ ζ q, hσ]
  exact ⟨fix a (by simp), fix b (by simp)⟩

end fast_growing_bounds_algebraic.bounded_field_degree_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
