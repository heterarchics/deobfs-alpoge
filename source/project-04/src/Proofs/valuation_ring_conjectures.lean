import Proofs.cone_valuation_height_bounds

namespace bounded_height_framework.transcendence_height_bounds

open height_bound_conjectures_2 height_bound_conjectures_2.Cone height_bound_conjectures_2.reduction_axioms

def integrally_closed_local_rings_conjecture : Prop := ∀ (B : Type) [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra ℚ B]
  [Algebra.EssFiniteType ℚ B] [Algebra.FormallySmooth ℚ B], IsIntegrallyClosed B

def valuation_ring_extension_conjecture : Prop := ∀ (K : Type) [Field K] (B : Subring K), IsNoetherianRing B → IsIntegrallyClosed B →
  IsFractionRing B K → ∀ x ∉ B, ∃ O : Subring K, B ≤ O ∧ (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) ∧
    (∀ y ∈ O, ∃ b ∈ B, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ O ∧ y = b * s⁻¹) ∧ x ∉ O

def valuation_subring_avoidance_conjecture : Prop := ∀ (n : ℕ) (X : transcendence_cone_data n) (A : Subalgebra ℚ X.K), A.FG → Algebra.FormallySmooth ℚ A →
  IsFractionRing A X.K → (∀ i, X.τ i ∈ A) → (∀ i, ∀ w ∈ A, X.D i w ∈ A) → ∀ φ ∉ A, ∃ O : ValuationSubring X.K,
    n_residue_valuation_subring n O ∧ (∀ w ∈ A, w ∈ O) ∧ φ ∉ O ∧ ∀ u, ((∀ l, O.valuation (u l) = 1) → multiplicity_limsup X.D u ∈ O) ∧
      ∀ π, O.valuation π < 1 → π * multiplicity_limsup X.D u ∈ O

def valuation_integrality_derivations : Prop := integrally_closed_local_rings_conjecture → valuation_ring_extension_conjecture → cone_valuation_subring_property_cone_fundamental_theory_2 → valuation_subring_avoidance_conjecture

end bounded_height_framework.transcendence_height_bounds
