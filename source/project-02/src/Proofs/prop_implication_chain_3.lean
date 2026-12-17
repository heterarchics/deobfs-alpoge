import Proofs.valuation_chart_existence
import Proofs.valuation_scaling_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem prop_implication_chain_d_result : final_lift_implication := by
  intro K hN r_expression hH hT h_module_ext L Ω F _ _ _ _ _ _ t hB hg C b
  have main : ∀ (n : ℕ) (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), S.n = n → good_model b.1 M →
      ∃ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S'), good_model b.1 M' ∧ S'.degree_parity_condition ∧ ∀ j, ext_is_good L b.1 j → M.involution_pairing_property j → M'.involution_pairing_property j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rintro S M rfl hM
    have hM' := K.fill L Ω F t hB C.X b S M hM
    have step : (∃ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S'), good_model b.1 M' ∧ S'.n < S.n ∧
        ∀ j, ext_is_good L b.1 j → M.involution_pairing_property j → M'.involution_pairing_property j) →
        ∃ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S'), good_model b.1 M' ∧ S'.degree_parity_condition ∧ ∀ j, ext_is_good L b.1 j → M.involution_pairing_property j → M'.involution_pairing_property j := by
      rintro ⟨S₁, M₁, h1, h2, h3⟩
      obtain ⟨S₂, M₂, h4, h5, reduction_coordinate_height_dichotomy⟩ := ih _ h2 S₁ M₁ rfl h1
      exact ⟨S₂, M₂, h4, h5, fun j hj h => reduction_coordinate_height_dichotomy j hj (h3 j hj h)⟩
    by_cases hS : S.degree_nonneg_condition
    swap
    · exact step (hT L Ω F t hB hg C.X b S M hM' hS)
    by_cases hc : ∃ β ∈ S.count_in_N, S.d β.1 = 0 ∧ S.d (S.H_dominates_image β).1 = 0
    · exact step (h_module_ext L Ω F t hB hg C.X b S M hM' hS hc)
    obtain ⟨E, S', M', e, new, hE, hq, h', R, hj⟩ := hH L Ω F t hB C.X b S M hM (· ≠ 0)
    obtain ⟨r1, -, r2⟩ := r_expression L Ω F S S' M M' e E new hE R
    have aeval_intertwining : S'.degree_nonneg_condition := fun i' => by
      rcases R.all i' with ⟨i, rfl⟩ | ⟨β, hβ, rfl⟩
      · rw [r1, e.genus_2]
        exact hS i
      · exact ⟨(r2 β hβ).1.ge, fun _ => (R.exists_independent_single_family β hβ).2.1⟩
    have sum_map_inl_x : ∀ β ∈ S.count_in_N, (S'.d (e.up β).1 = 0 ↔ S'.d (S'.H_dominates_image (e.up β)).1 ≠ 0) := by
      intro β hβ
      rw [e.fst, r1]
      by_cases h1 : β ∈ E
      · rw [(R.cut β h1).1, (r2 β h1).1]
        simpa using ((hq β hβ).mp (.inl h1)).1
      by_cases h2 : S.H_dominates_image β ∈ E
      · have := (R.cut _ h2).2
        rw [S.involution_is_identity] at this
        rw [this, (r2 _ h2).1]
        simpa using ((hq β hβ).mp (.inr h2)).1
      · rw [R.keep β h1 h2, e.fst, r1]
        have h3 := (hq β hβ).not.mp (not_or.mpr ⟨h1, h2⟩)
        exact ⟨fun h h' => hc ⟨β, hβ, h, h'⟩, fun h => not_not.mp fun h' => h3 ⟨h', h⟩⟩
    refine ⟨S', M', h', ⟨aeval_intertwining, fun β' hβ' => ?_⟩, hj⟩
    refine Iff.trans ?_ ⟨fun h => lt_of_le_of_ne (aeval_intertwining _).1 (Ne.symm h), ne_of_gt⟩
    rcases R.all β'.1 with ⟨i, hi⟩ | ⟨β, hβ, hi⟩
    · obtain ⟨β, rfl⟩ := e.surjective_cover β' i hi.symm
      exact sum_map_inl_x β ((R.nodes β).mp hβ')
    · rcases ((r2 β hβ).2 β' hβ').mp hi.symm with rfl | rfl <;> rw [S'.involution_is_identity]
      · exact iff_not_comm.mp (sum_map_inl_x β (hE β hβ).1)
      · exact iff_not_comm.mp (sum_map_inl_x _ (S.action_membership_equiv.mpr (hE β hβ).1))
  obtain ⟨S, M, hM, hK⟩ := (hN L Ω F t hB hg C).1 b
  obtain ⟨S', M', h1, h2, h3⟩ := main _ S M rfl hM.pre
  refine ⟨S', M', K.fill L Ω F t hB C.X b S' M' h1, h2, fun γ hγ =>
    h3 ⟨C.ρ γ, γ.toRingEquiv, C.aeval_intertwining γ⟩ ⟨fun c => ?_, fun c => (hγ c).symm⟩ (hK γ hγ)⟩
  exact γ.commutes ⟨algebraMap L Ω c, C.N.1.algebraMap_mem (algebraMap L _ c)⟩

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
