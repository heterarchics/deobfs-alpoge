import Proofs.valuation_size_bounds

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal Classical

theorem prop_l_holds_valuation_implication_chain_2 : index_function_comparison_prop := by
  intro F M _ _ _ r I h A B hA hB
  obtain ⟨c, hc⟩ := h.low A hA
  refine ⟨c, fun n => ?_⟩
  have h0 : ∀ j : ℕ, (n + c) • norm_of_finset id A - j • norm_of_finset id B ≤ (n + c) • norm_of_finset id A := fun j =>
    sub_le_self _ (nsmul_nonneg (log_size_nonneg id B) j)
  have h1 : ∀ j d : ℕ, bounded_independent_size F (bounded_set_by_valuation_function F ((n + c) • norm_of_finset id A - j • norm_of_finset id B)) d →
      bounded_independent_size F (bounded_set_by_valuation_function F ((n + c) • norm_of_finset id A)) (d + j * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro d hd
      rw [succ_nsmul, ← sub_sub] at hd
      exact (ih _ (h.cut A B hA hB (n + c) _ d (h0 j) hd)).mono subset_rfl (le_of_eq (by ring))
  obtain ⟨d, h2, h3⟩ := ((h.upper A hA (n + c)).mono (bounded_set_by_valuation_function.mono (h0 (n + c))) le_rfl).common_zero_gives_projective_point
  exact ⟨d, by rwa [smul_sub], h1 _ d h3 _ (hc n)⟩

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
