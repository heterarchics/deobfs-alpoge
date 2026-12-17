import Proofs.abelian_variety_nullstellensatz

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry

theorem scheme_opens_preimage_ideal {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) :
    ∃ I : Ideal R, ∀ (S : Type) [CommRing S] (f : R →+* S), ⊤ ≤ (spec_map_of_ring_hom_abelian_variety_computability f ≫ P) ⁻¹ᵁ U ↔ I.map f = ⊤ := by
  let Z : Set (PrimeSpectrum R) := ((P ⁻¹ᵁ U : Set (Spec (.of R))))ᶜ
  have morphism_evaluation_at_points : IsClosed Z := (P ⁻¹ᵁ U).isOpen.isClosed_compl
  have h_eval_vanishes : PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Z : Set R) = Z := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, morphism_evaluation_at_points.closure_eq]
  refine ⟨PrimeSpectrum.vanishingIdeal Z, fun S _ f => ?_⟩
  have key : ∀ q : PrimeSpectrum S, q ∈ (spec_map_of_ring_hom_abelian_variety_computability f ≫ P) ⁻¹ᵁ U ↔
      ¬ Ideal.map f (PrimeSpectrum.vanishingIdeal Z) ≤ q.asIdeal := by
    intro q
    rw [Ideal.map_le_iff_le_comap]
    have : q ∈ (spec_map_of_ring_hom_abelian_variety_computability f ≫ P) ⁻¹ᵁ U ↔ PrimeSpectrum.comap f q ∉ Z :=
      ⟨fun h h' => h' h, fun h => not_not.1 h⟩
    rw [this]
    conv_lhs => rw [← h_eval_vanishes, PrimeSpectrum.mem_zeroLocus]
    exact Iff.rfl
  constructor
  · intro h
    by_contra kernel_nonzero
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
    exact (key ⟨M, hM.isPrime⟩).1 (h (Set.mem_univ _)) hle
  · intro h q _
    exact (key q).2 fun hle => q.2.ne_top (eq_top_iff.2 (h ▸ hle))

end abelian_variety_computability
