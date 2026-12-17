import Proofs.galois_stabilizer_arithmetic_2

namespace galois_stabilizer_arithmetic.geometric_integrality_composition

open CategoryTheory AlgebraicGeometry MonObj Limits MonoidalCategory CartesianMonoidalCategory

theorem geometrically_integral_composition_geometric_integrality_composition {F : Type} [Field F] {X Y : Scheme} (u : X ⟶ Y) (s : Y ⟶ Spec (.of F))
    [IsSchemeTheoreticallyDominant u] [QuasiCompact u] [GeometricallyIntegral (u ≫ s)] :
    GeometricallyIntegral s := by
  refine ⟨fun K _ y Z a b h => ?_⟩
  have : Flat a := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsIntegral (pullback u a) := GeometricallyIntegral.geometrically_isIntegral y _ _
    ((IsPullback.of_hasPullback u a).paste_vert h)
  have := IsSchemeTheoreticallyDominant.isReduced (pullback.snd u a)
  have h1 := ((IrreducibleSpace.isIrreducible_univ _).image _
    (pullback.snd u a).continuous.continuousOn).closure
  rw [Set.image_univ, (pullback.snd u a).denseRange.closure_eq] at h1
  have : IrreducibleSpace Z := { isPreirreducible_univ := h1.2, toNonempty := ⟨h1.1.some⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end galois_stabilizer_arithmetic.geometric_integrality_composition
