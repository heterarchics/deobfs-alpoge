module
public import Proofs.ultrafilter_height_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection

private theorem intermediate_field_transcendence_basis_lift {L K : Type} [Field L] [CharZero L] [Field K] [CharZero K]
    (κ : IntermediateField ℚ L) (y : Finset L) (ι : K →+* L)
    (hr : ι.fieldRange = Subfield.closure ((κ : Set L) ∪ y)) :
    ∃ (κ' : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
      (∀ x, x ∈ κ' ↔ ι x ∈ κ) ∧ (⊤ : IntermediateField κ' K).FG ∧ IsTranscendenceBasis κ' T := by
  classical
  let κ' : IntermediateField ℚ K := κ.comap ι.toRatAlgHom
  have hκ' : ∀ x, x ∈ κ' ↔ ι x ∈ κ := fun x => Iff.rfl
  have hinj : Function.Injective ι := ι.injective
  have hrange : ∀ a ∈ (κ : Set L) ∪ y, ∃ b, ι b = a := fun a ha => by
    have : a ∈ ι.fieldRange := hr ▸ Subfield.subset_closure ha
    exact this
  let y' : Finset K := y.preimage ι hinj.injOn
  have hs : IntermediateField.adjoin κ' (y' : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro k _
    have hle : Subfield.closure ((κ : Set L) ∪ y) ≤
        (IntermediateField.adjoin κ' (y' : Set K)).toSubfield.map ι := by
      rw [Subfield.closure_le]
      intro a ha
      obtain ⟨b, rfl⟩ := hrange a ha
      refine Subfield.mem_map.mpr ⟨b, ?_, rfl⟩
      rcases ha with ha | ha
      · exact (IntermediateField.adjoin κ' (y' : Set K)).algebraMap_mem (⟨b, (hκ' b).mpr ha⟩ : κ')
      · exact IntermediateField.subset_adjoin κ' (y' : Set K) (by simpa [y'] using ha)
    have hk : ι k ∈ Subfield.closure ((κ : Set L) ∪ y) := hr ▸ ι.mem_fieldRange_self k
    obtain ⟨b, hb, h_dim_bound⟩ := Subfield.mem_map.mp (hle hk)
    exact hinj h_dim_bound ▸ hb
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ' (y' : Set K)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, height_one_spectrum_of_maximal, hbasis⟩ := exists_isTranscendenceBasis_subset (R := κ') (y' : Set K)
  haveI : Finite t := ((y'.finite_toSet).subset height_one_spectrum_of_maximal).to_subtype
  refine ⟨κ', Nat.card t, Subtype.val ∘ (Finite.equivFin t).symm, hκ', ⟨y', hs⟩, ?_⟩
  exact hbasis.comp_equiv (Finite.equivFin t).symm

theorem finitely_generated_transcendence_extension_ultrafilter_height_main_assembly_3 : finitely_generated_transcendence_extension_ultrafilter_height_main_assembly_2 := by
  intro L _ _ κ y
  let M : Subfield L := Subfield.closure ((κ : Set L) ∪ y)
  haveI : CharZero M := M.subtype.charZero
  obtain ⟨κ', s, T, h1, h2, h3⟩ := intermediate_field_transcendence_basis_lift κ y M.subtype (Subfield.fieldRange_subtype M)
  exact ⟨M, inferInstance, inferInstance, M.subtype, κ', s, T, h1, h2, h3, Subfield.fieldRange_subtype M⟩

end bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
