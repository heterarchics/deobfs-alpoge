import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals

namespace invariant_function_structure

namespace artin_l_frobenius

namespace galois_character_descend

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

abbrev fixed_field_of_character_galois_character_descend (ψ : Gal(L/K) →* ℂˣ) : IntermediateField K L :=
  IntermediateField.fixedField ψ.ker

def character_descend_to_fixed_field (ψ : Gal(L/K) →* ℂˣ) : Gal(↥(fixed_field_of_character_galois_character_descend ψ)/K) →* ℂˣ :=
  (QuotientGroup.lift ψ.ker ψ le_rfl).comp
    (IsGalois.normalAutEquivQuotient ψ.ker).symm.toMonoidHom

theorem descended_character_compatibility (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) :
    character_descend_to_fixed_field ψ (AlgEquiv.restrictNormalHom (fixed_field_of_character_galois_character_descend ψ) σ) = ψ σ := by
  have h : (IsGalois.normalAutEquivQuotient ψ.ker).symm
      (AlgEquiv.restrictNormalHom (fixed_field_of_character_galois_character_descend ψ) σ) = (QuotientGroup.mk σ : Gal(L/K) ⧸ ψ.ker) := by
    rw [MulEquiv.symm_apply_eq, IsGalois.normalAutEquivQuotient_apply]
  simp only [character_descend_to_fixed_field, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h]
  rfl

theorem descended_character_injective (ψ : Gal(L/K) →* ℂˣ) : Function.Injective (character_descend_to_fixed_field ψ) := by
  have hl : Function.Injective (QuotientGroup.lift ψ.ker ψ le_rfl) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [QuotientGroup.eq_one_iff]
      simpa using hx
  exact hl.comp (MulEquiv.injective _)

end

end galois_character_descend

end artin_l_frobenius

end invariant_function_structure
