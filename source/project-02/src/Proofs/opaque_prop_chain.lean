import Proofs.valuation_chart_existence
import Proofs.valuation_scaling_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem opaque_implication_chain_nine : prop_implication_chain_9 := by
  intro G K hT hP L Ω F _ _ _ _ _ _ t hB X b S M hM T hL
  let s := S.count_in_N.filter fun β => (S.H_dominates_image β).1 ∈ T ∧ S.val (S.H_dominates_image β).1 = 2
  have tail_span : ∀ β ∈ s, S.tail_span β ∈ s ∧ S.tail_span β ≠ β ∧ S.tail_span (S.tail_span β) = β := by
    intro β hβ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨f1, f2, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and⟩ := (K.skel L S).2.2.2.1 β h1 h2.2
    exact ⟨Finset.mem_filter.mpr ⟨f1, by rwa [(pair_four_eq_and _ (S.action_membership_equiv.mpr f1)).mpr (.inr rfl)]⟩, f2, parametric_hypotheses_imply_cardinality_bound⟩
  obtain ⟨r, hr, r1, -⟩ := group_weight_difference S.tail_span s (fun β h => (tail_span β h).1) (fun β h => (tail_span β h).2.2)
    (fun β h => (tail_span β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have A : ∀ β ∈ s, ∃ (p p' : F) (c : Ω), M.has_rational_expansion β p ∧ M.has_rational_expansion (S.tail_span β) p' ∧ c ≠ 0 ∧ neg_log (b.1 c) = M.chain_property β ∧
      p * p' = algebraMap Ω F c := fun β hβ =>
    have h := Finset.mem_filter.mp hβ
    hP L Ω F t hB X b S M hM β h.1 h.2.2 (hL.small _ h.2.1).1 (hL.two_element_finset β h.1 h.2.1 (tail_span β hβ).2.1)
  have B : ∀ β ∈ S.count_in_N, (S.H_dominates_image β).1 ∈ T → ∃ p, M.has_rational_expansion β p := fun β hβ h =>
    (hT L Ω F t hB X b S M hM β hβ).1 (hL.small _ h).1
  choose! p p' c h1 h2 h3 h4 h5 using A
  choose! q hq using B
  have lt : ∀ β ∈ s, b.1 (c β) < 1 := fun β hβ => (valuation_pos_iff_lt_one_reduced_basis_valuation ((map_ne_zero _).mpr (h3 β hβ))).mp (by
    rw [h4 β hβ]
    exact add_pos ((K.coord L Ω F t hB X b S M hM β).2.2.2 (Finset.mem_filter.mp hβ).1).1
      ((K.coord L Ω F t hB X b S M hM _).2.2.2 (Finset.mem_filter.mp (tail_span β hβ).1).1).1)
  refine ⟨fun β => if β ∈ r then p β else if β ∈ s then p' (S.tail_span β) else q β, fun β hβ beta_in_t => ?_⟩
  by_cases hs : β ∈ s
  · obtain ⟨f1, -, parametric_hypotheses_imply_cardinality_bound⟩ := tail_span β hs
    by_cases h : β ∈ r
    · simp only [if_pos h, if_neg ((r1 β hs).mp h), if_pos f1, parametric_hypotheses_imply_cardinality_bound]
      exact ⟨h1 β hs, fun _ => ⟨c β, h3 β hs, lt β hs, h4 β hs, h5 β hs⟩⟩
    · simp only [if_neg h, if_pos hs, if_pos (not_not.mp ((r1 β hs).not.mp h))]
      refine ⟨by simpa only [parametric_hypotheses_imply_cardinality_bound] using h2 _ f1, fun _ => ⟨c _, h3 _ f1, lt _ f1, ?_, (mul_comm _ _).trans (h5 _ f1)⟩⟩
      rw [h4 _ f1, reduction_problem_data.chain_property, reduction_problem_data.chain_property, parametric_hypotheses_imply_cardinality_bound, add_comm]
  · simp only [if_neg hs, if_neg fun h => hs (hr h)]
    refine ⟨hq β hβ beta_in_t, fun hf => (hs (Finset.mem_filter.mpr ⟨hβ, beta_in_t, ((hL.small _ beta_in_t).2.resolve_left ?_)⟩)).elim⟩
    intro h1
    unfold galois_frame_structure.tail_span at hf
    split_ifs at hf with h
    · obtain ⟨γ, g1, g2, galois_factor_multiplicative⟩ := h
      exact g2 (S.conjugation_injective (Finset.card_le_one.mp h1.le _ (Finset.mem_filter.mpr ⟨S.action_membership_equiv.mpr g1, galois_factor_multiplicative⟩) _
        (Finset.mem_filter.mpr ⟨S.action_membership_equiv.mpr hβ, rfl⟩)))
    · exact hf rfl

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
