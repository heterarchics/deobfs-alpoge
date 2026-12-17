import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.field_embedding_automorphism
import Proofs.algebraically_closed_field_iso

namespace ring_automorphism_lifting.K

open MvPolynomial
variable {A ι κ : Type} [CommRing A]

theorem exists_isometry_to_cls {F Ω : Type} [Field F] [Countable F] [Field Ω] [IsAlgClosed Ω]
    (i : F →+* ℂ) (e : F →+* Ω) {X : Set Ω} (hX : X.Countable) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (e' : F →+* L) (f : L →+* Ω) (g : L →+* ℂ),
      f.comp e' = e ∧ g.comp e' = i ∧ X ⊆ f.range := by
  exact factorization_through_alg_closed i e hX

end ring_automorphism_lifting.K
