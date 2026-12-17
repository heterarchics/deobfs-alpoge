module
public import Proofs.valuation_transcendence_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open IntermediateField

namespace intermediate_field_finite_generation
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem intermediate_field_fg_intermediate_field_finite_generation (t : K) [FiniteDimensional F⟮t⟯ K] :
    (⊤ : IntermediateField F K).FG := by
  have : Algebra.EssFiniteType F F⟮t⟯ :=
    IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_singleton t))
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.comp F F⟮t⟯ K
  exact fg_top F K

theorem trdeg_eq_one_transcendental (t : K) (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] :
    Algebra.trdeg F K = 1 := by
  have hb : IsTranscendenceBasis F ![t] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr ht, ?_⟩
    have hr : Set.range ![t] = {t} := by simp
    rw [hr, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

end intermediate_field_finite_generation

open intermediate_field_finite_generation in
theorem field_extension_property_implication_valuation_transcendence_main_3 : intermediate_field_finite_generation := by
  intro F K _ _ _ h
  obtain ⟨⟨t, ht, hfin⟩, hclosed⟩ := h
  exact ⟨intermediate_field_fg_intermediate_field_finite_generation t, trdeg_eq_one_transcendental t ht, fun x hx => hclosed x hx⟩

end bounded_height_framework.valuation_transcendence_main
