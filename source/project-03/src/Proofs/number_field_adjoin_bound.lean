module
public import Proofs.discriminant_height_bound_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open Module

private theorem number_field_adjoin_subset_bound (F : Type) [Field F] [NumberField F] (S : Set F)
    (hS : IntermediateField.adjoin ℚ S = ⊤) :
    ∀ (n : ℕ) (T : Finset F), (T : Set F) ⊆ S →
      finrank (IntermediateField.adjoin ℚ (T : Set F)) F = n →
      ∃ U : Finset F, (U : Set F) ⊆ S ∧ U.card + 1 ≤ T.card + n ∧
        IntermediateField.adjoin ℚ (U : Set F) = ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hTS hn
    by_cases htop : IntermediateField.adjoin ℚ (T : Set F) = ⊤
    · refine ⟨T, hTS, ?_, htop⟩
      have hpos : 0 < finrank (IntermediateField.adjoin ℚ (T : Set F)) F := finrank_pos
      omega
    · have hnot : ¬ S ⊆ IntermediateField.adjoin ℚ (T : Set F) := by
        intro hsub
        apply htop
        rw [eq_top_iff, ← hS]
        exact IntermediateField.adjoin_le_iff.mpr hsub
      obtain ⟨s, hsS, h_mul_le_13⟩ := Set.not_subset.mp hnot
      classical
      have hlt : IntermediateField.adjoin ℚ (T : Set F) <
          IntermediateField.adjoin ℚ ((insert s T : Finset F) : Set F) := by
        refine lt_of_le_of_ne (IntermediateField.adjoin.mono _ _ _ ?_) ?_
        · simp
        · intro heq
          apply h_mul_le_13
          rw [heq]
          exact IntermediateField.subset_adjoin _ _ (by simp)
      have h_annulus_bound := IntermediateField.finrank_lt_of_gt (L := F) hlt
      obtain ⟨U, hUS, hcard, hU⟩ := ih _ (hn ▸ h_annulus_bound) (insert s T)
        (by simpa [Set.insert_subset_iff] using ⟨hsS, hTS⟩) rfl
      refine ⟨U, hUS, ?_, hU⟩
      have := Finset.card_insert_le s T
      omega

theorem finite_basis_extraction_alias : finite_basis_extraction_height_conjectures_and_cross_ratio := by
  intro F _ _ S hS
  have hbot : finrank (IntermediateField.adjoin ℚ ((∅ : Finset F) : Set F)) F = finrank ℚ F := by
    rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot']
  obtain ⟨U, hUS, hcard, hU⟩ := number_field_adjoin_subset_bound F S hS _ ∅ (by simp) hbot
  refine ⟨U, hUS, ?_, hU⟩
  rw [Finset.card_empty] at hcard
  omega

end bounded_height_framework.height_conjectures_and_cross_ratio
