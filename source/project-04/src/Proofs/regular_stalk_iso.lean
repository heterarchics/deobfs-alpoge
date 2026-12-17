module
public import Proofs.kahler_differential_scheme_2
public import Proofs.projective_chamber_cover

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry

section

attribute [-instance] V_structure.charZero_instance_V_K

private theorem is_regular_ring_from_poly_iso (b : Fin 2)
    (e : Γ(proj_scheme, basic_open_of_variable b) ≃+* Polynomial ℚ) :
    IsRegularRing Γ(proj_scheme, (affine_open_cover b).1) :=
  IsRegularRing.of_ringEquiv e.symm

private theorem stalk_is_regular_local_ring (U : proj_scheme.affineOpens)
    [IsRegularRing Γ(proj_scheme, U.1)] (y : proj_scheme) (hy : y ∈ U.1) :
    IsRegularLocalRing (proj_scheme.presheaf.stalk y) := by
  let p := (U.2.primeIdealOf ⟨y, hy⟩).asIdeal
  let := proj_scheme.presheaf.algebra_section_stalk (⟨y, hy⟩ : U.1)
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (proj_scheme.presheaf.stalk (⟨y, hy⟩ : U.1))).toRingEquiv

theorem iso_implies_regular_stalks : iso_implies_regular := by
  intro h y
  obtain hy | hy := projective_scheme_covered_by_two_chambers y
  · obtain ⟨e, -⟩ := h 0
    have := is_regular_ring_from_poly_iso 0 e
    exact stalk_is_regular_local_ring (affine_open_cover 0) y hy
  · obtain ⟨e, -⟩ := h 1
    have := is_regular_ring_from_poly_iso 1 e
    exact stalk_is_regular_local_ring (affine_open_cover 1) y hy

end

end bounded_height_framework.V.extended_scheme_height_properties
