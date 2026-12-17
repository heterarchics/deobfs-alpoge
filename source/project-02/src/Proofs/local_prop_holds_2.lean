import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem loc_prop_1_holds : local_triple_implication_approximation := by
  intro T hD L Ω F _ _ _ _ _ _ t hB X b S M hM U μ mu_is_nonzero μ1 h
  obtain ⟨S', M', e, h', p1, -, p2, two_pow_le_ack_three⟩ := T.drop L Ω F t hB X b S M hM U h.h_small_set
  have out : ∀ i, e.ι i ∉ U := fun i => (p1 _).mpr ⟨i, rfl⟩
  obtain ⟨nd, dg⟩ := hD L Ω F S S' M M' e U h.two p2 out
  have sk := T.loc.skel L S
  have skeleton_result := T.loc.skel L S'
  have ou : ∀ β, (e.up β).1 ∉ U := fun β => e.fst β ▸ out _
  have one_then_delta : ∀ β : S'.dependent_pair_type, S'.d β.1 = S.d (e.up β).1 := fun β => by rw [e.fst, dg]
  have hS : S'.degree_parity_condition := ⟨fun i => by rw [dg, ← e.genus_2]; exact h.aeval_intertwining _, fun β hβ => by
    rw [one_then_delta, one_then_delta, p2]
    exact h.alt _ ((nd β).mp hβ) (ou β)⟩
  have swap_fin_two_bounded_poly_construction : ∀ β ∈ S'.count_in_N, (S.H_dominates_image (e.up (S'.H_dominates_image β))).1 ∈ U ↔ (S.H_dominates_image (e.up β)).1 ∈ U := fun β hβ => by
    rw [p2, galois_frame_structure.next]
    split_ifs with h1
    · obtain ⟨f1, -, -, pair_four_eq_and⟩ := sk.2.2.2.1 _ ((nd β).mp hβ) (h.two _ h1)
      rw [(pair_four_eq_and _ (S.action_membership_equiv.mpr f1)).mpr (.inr rfl)]
    · rw [S.involution_is_identity]
      exact iff_of_false (ou β) h1
  have en : ∀ β ∈ S'.two_element_finset, e.up β ∈ S.two_element_finset := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    exact Finset.mem_filter.mpr ⟨(nd β).mp a1, one_then_delta β ▸ a2⟩
  have ha : ∀ β ∈ S'.two_element_finset, S'.tail_span β ∈ S'.two_element_finset ∧
      ((S.H_dominates_image (e.up β)).1 ∈ U ↔ (S.H_dominates_image (e.up (S'.tail_span β))).1 ∉ U) := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨v2, e2⟩ := (skeleton_result.2.2.2.2.1 hS β a1).2 hβ
    obtain ⟨f1, f2, -, pair_four_eq_and⟩ := skeleton_result.2.2.2.1 β a1 v2
    have one_le_I1 := S'.action_membership_equiv.mpr a1
    have three_le_two_pow_I1 := S'.action_membership_equiv.mpr f1
    refine ⟨e2, ?_⟩
    rw [← swap_fin_two_bounded_poly_construction β a1, ← swap_fin_two_bounded_poly_construction _ f1]
    refine h.one _ ((nd _).mp one_le_I1) _ ((nd _).mp three_le_two_pow_I1) (fun h1 => f2 (S'.conjugation_injective (e.up.injective h1)).symm)
      (by rw [e.fst, e.fst, (pair_four_eq_and _ three_le_two_pow_I1).mpr (.inr rfl)]) (ou _) ?_
    rw [← one_then_delta]
    exact (hS.2 _ one_le_I1).mpr (by rwa [S'.involution_is_identity])
  refine ⟨S', M', S'.two_element_finset.filter fun β => (S.H_dominates_image (e.up β)).1 ∈ U, h', hS, ⟨Finset.filter_subset _ _, fun β hβ => ?_⟩,
    ⟨mu_is_nonzero, μ1⟩, fun β hβ => ?_⟩
  · simp only [Finset.mem_filter (s := S'.two_element_finset), hβ, (ha β hβ).1, true_and]
    exact (ha β hβ).2
  · obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    have a3 := (ha β a1).2.mp a2
    have l1 := h.len _ (en β a1)
    have q_times_H1_times_exp_le_H1_pi := h.len _ (en _ (ha β a1).1)
    have n1 := (Finset.mem_filter.mp a1).1
    rw [if_pos a2] at l1
    rw [if_neg a3] at q_times_H1_times_exp_le_H1_pi
    rw [two_pow_le_ack_three _ (Finset.mem_filter.mp (ha β a1).1).1, if_neg a3, two_pow_le_ack_three β n1, if_pos a2, reduction_problem_data.chain_property]
    have := ((T.loc.coord L Ω F t hB X b S M hM _).2.2.2 (sk.2.2.2.1 _ ((nd β).mp n1) (h.two _ a2)).1).1
    exact ⟨q_times_H1_times_exp_le_H1_pi, by linarith⟩

end bounded_height_framework.scheme_height_bounds.Loc
