module
public import Proofs.weierstrass_galois_data

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem galois_automorphism_lift_2 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [IsGalois ℚ L] (a₀ a : F →+* L) : ∃ t : L ≃ₐ[ℚ] L, (t : L →+* L).comp a₀ = a := by
  let e := a₀.toRatAlgHom.equivFieldRange
  let φ : a₀.toRatAlgHom.fieldRange →ₐ[ℚ] L := a.toRatAlgHom.comp e.symm.toAlgHom
  refine ⟨AlgEquiv.ofBijective (φ.liftNormal L) (AlgHom.normal_bijective ℚ L L _), ?_⟩
  ext x
  have h := φ.liftNormal_commutes L (e x)
  simpa [φ, e] using h

end valuation_height_bounds_4.entropy_structure
