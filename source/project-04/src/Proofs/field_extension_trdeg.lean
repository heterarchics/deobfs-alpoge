module
public import Proofs.valuation_transcendence_6

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open IntermediateField

namespace extension_field
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem finite_gen_over_Q_preserved (t : K) [FiniteDimensional F⟮t⟯ K] :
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

end extension_field

open extension_field in
theorem field_extension_property_implication_valuation_transcendence_main_3 : extension_field := by
  intro F K _ _ _ h
  obtain ⟨⟨t, ht, hfin⟩, hclosed⟩ := h
  exact ⟨finite_gen_over_Q_preserved t, trdeg_eq_one_transcendental t ht, fun x hx => hclosed x hx⟩

end bounded_height_framework.valuation_transcendence_main
