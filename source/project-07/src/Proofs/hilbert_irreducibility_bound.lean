module
public import Proofs.rational_point_cardinality_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cardinality_bounds_decomposition

namespace hilbert_irreducibility_bound

theorem hilbert_irreducibility_zassenhaus_bound {U : ℕ → ℕ} (hU : polynomial_fiber_finiteness_bound U) {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]
    {P : Polynomial (Polynomial ℚ)} {t y : K} (hK : valuation_height_bounds_4.heights_valuations_kahler.transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K)
    (hg : 2 ≤ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank ℚ K) (hM : valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full P t y) (hD : valuation_height_bounds_4.heights_valuations_kahler.bounded_bivariate_polynomial P n)
    (hP : P.IsPrimitive) (Z : Finset (ℚ × ℚ)) (morphism_evaluation_at_points : ∀ p ∈ Z, P.evalEval p.1 p.2 = 0) : Z.card ≤ U n := by
  have hsub : (↑Z : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun p hp => morphism_evaluation_at_points p hp
  have h := (Set.encard_le_encard hsub).trans (hU n K P t y hK hg hM hD hP)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

end hilbert_irreducibility_bound

theorem polynomial_factorization_cardinality_bound_holds : hilbert_irreducibility_bound := by
  intro U m N S hU hS
  obtain ⟨K, _, _, P, t, y, φ, hK, hg, hM, hD, hP, house_zero_eq_zero_house_function_and_theta_polynomials, last_component_2⟩ := hS
  have himage : (S.image φ).card ≤ U N :=
    hilbert_irreducibility_bound.hilbert_irreducibility_zassenhaus_bound hU hK hg hM hD hP (S.image φ) (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact house_zero_eq_zero_house_function_and_theta_polynomials x hx)
  calc S.card ≤ N * (S.image φ).card := Finset.card_le_mul_card_image (f := φ) S N (fun w _ => last_component_2 w)
    _ ≤ N * U N := Nat.mul_le_mul_left N himage

end bounded_height_framework.divisor_bound_lattice_geometry.cardinality_bounds_decomposition
