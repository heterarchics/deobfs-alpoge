import Proofs.valuation_chart_existence
import Proofs.valuation_scaling_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem main_result_209 : extension_to_finite_subset_reduction_implication := by
  intro h_ideal_6 hH h_im_bound L Ω F _ _ _ _ _ _ t hB X b S M hM q
  let s := S.count_in_N.filter fun β => q (S.d β.1) ∧ q (S.d (S.H_dominates_image β).1)
  have group_span_via_action : ∀ β ∈ s, S.H_dominates_image β ∈ s := fun β hβ => Finset.mem_filter.mpr
    ⟨S.action_membership_equiv.mpr (Finset.mem_filter.mp hβ).1, by rw [S.involution_is_identity]; exact (Finset.mem_filter.mp hβ).2.symm⟩
  obtain ⟨E, hs, e1, -⟩ := group_weight_difference S.H_dominates_image s group_span_via_action (fun β _ => S.involution_is_identity β)
    (fun β h => S.mem_onepoint_image_iff.mp (Finset.mem_filter.mp h).1) (fun _ => True) fun _ _ => .inl trivial
  have hE : S.is_independent_set E := fun β hβ => ⟨(Finset.mem_filter.mp (hs hβ)).1, (e1 β (hs hβ)).mp hβ⟩
  have hq : ∀ β ∈ S.count_in_N, β ∈ E ∨ S.H_dominates_image β ∈ E ↔ q (S.d β.1) ∧ q (S.d (S.H_dominates_image β).1) := fun β hβ =>
    ⟨fun h => (Finset.mem_filter.mp (h.elim (fun h => hs h) fun h => S.involution_is_identity β ▸ group_span_via_action _ (hs h))).2,
      fun h => or_iff_not_imp_right.mpr (e1 β (Finset.mem_filter.mpr ⟨hβ, h⟩)).mpr⟩
  have H := hH L Ω F t hB X b S M hM
  choose! c c0 c1 using fun β hβ => (H β hβ).1
  obtain ⟨S', M', e, new, h', R, hm⟩ := h_ideal_6 L Ω F t hB X b S M hM E c hE fun β hβ =>
    (H β (hE β hβ).1).2.1 _ (c0 β (hE β hβ).1) (c1 β (hE β hβ).1)
  have pair_to_index : ∀ β ∈ E, M.degree_constraint b.1 β (M'.v (new β)) := fun β hβ =>
    ⟨c β, c0 β (hE β hβ).1, c1 β (hE β hβ).1, hm β hβ⟩
  refine ⟨E, S', M', e, new, hE, hq, h', R, fun j hj h i' => ?_⟩
  obtain ⟨π, ρ, h1, h2⟩ := h_im_bound L Ω F t hB X b S M hM j hj h
  rcases R.all i' with ⟨i, rfl⟩ | ⟨β, hβ, rfl⟩
  · exact ⟨e.ι (π i), fun f => by rw [e.v, e.v, (h1 i).2]⟩
  have n1 := (hE β hβ).1
  have shift_two_2 : ρ β ∈ S.count_in_N := S.mem_onepoint_image_iff.mpr fun h => S.mem_onepoint_image_iff.mp n1 (ρ.injective ((h2 β).2.1.trans h))
  rcases (hq _ shift_two_2).mpr (by
    rw [← (h2 β).2.1, (h2 _).1, (h2 _).1, (h1 _).1, (h1 _).1]
    exact (hq β n1).mp (.inl hβ)) with h3 | h3
  · exact ⟨_, (h2 β).2.2 n1 _ _ (pair_to_index β hβ) (pair_to_index _ h3)⟩
  · exact ⟨_, (h2 β).2.2 n1 _ _ (pair_to_index β hβ) (S.involution_is_identity (ρ β) ▸ (H _ (hE _ h3).1).2.2.2 _ (pair_to_index _ h3))⟩

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
