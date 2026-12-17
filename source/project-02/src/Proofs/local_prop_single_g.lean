import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_prop_implies_single_g : local_single_implication_g := by
  intro sk L Ω F _ _ _ _ S S' M M' e T two iterate_99 out
  have nd : ∀ β, β ∈ S'.count_in_N ↔ e.up β ∈ S.count_in_N := fun β => by
    rw [S'.mem_onepoint_image_iff, ← e.up.injective.ne_iff, iterate_99, galois_frame_structure.next]
    split_ifs with h
    · have : e.up β ∈ S.count_in_N := S.mem_onepoint_image_iff.mpr fun h' => out β.1 (by rwa [h', e.fst] at h)
      exact iff_of_true ((sk L S).2.2.2.1 _ this (two _ h)).2.1 this
    · exact S.mem_onepoint_image_iff.symm
  refine ⟨nd, fun i => ?_⟩
  rw [(sk L S).1, (sk L S').1, e.genus_2]
  congr 2
  refine Finset.card_bij (fun β _ => e.up β) (fun β h => ?_) (fun _ _ _ _ h => e.up.injective h) fun γ h => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(nd β).mp h1, by rw [e.fst, h2]⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    obtain ⟨β, rfl⟩ := e.surjective_cover γ i h2
    exact ⟨β, Finset.mem_filter.mpr ⟨(nd β).mpr h1, e.ι.injective (by rw [← e.fst, h2])⟩, rfl⟩

end bounded_height_framework.scheme_height_bounds.Loc
