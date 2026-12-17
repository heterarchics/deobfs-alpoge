module
public import Proofs.minimal_weierstrass_equation

@[expose] public section

namespace valuation_height_bounds_3

open IsDedekindDomain NumberField WeierstrassCurve Module

theorem exists_galois_extension_containing_finset (F : Type) [Field F] [NumberField F]
    (S : Finset (AlgebraicClosure F)) :
    ∃ L : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F L ∧ IsGalois F L ∧ ∀ x ∈ S, x ∈ L := by
  let M := FiniteGaloisIntermediateField.adjoin F (S : Set (AlgebraicClosure F))
  exact ⟨M.toIntermediateField, M.finiteDimensional, M.isGalois,
    fun x hx => FiniteGaloisIntermediateField.subset_adjoin F (S : Set (AlgebraicClosure F)) hx⟩

end valuation_height_bounds_3
