import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root
import Proofs.valuation_residue_approximation

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem main_result_208 : special_pair_structure_conditional := by
  intro hC hK h_module_ext hG L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have k := hK L Ω F b S V hb hV
  have ch := h_module_ext L Ω F b S V hb hV f hn.full
  let e := Fintype.equivFin S.ι
  let B := S.count_in_N.filter fun β => e β.1 < e (S.H_dominates_image β).1
  have power_bound_formula : ∀ β, β ∈ B ↔ β ∈ S.count_in_N ∧ e β.1 < e (S.H_dominates_image β).1 := fun β => Finset.mem_filter
  have triangular_map : ∀ β ∈ S.count_in_N, β ∉ B ↔ S.H_dominates_image β ∈ B := fun β hβ => by
    have := e.injective.ne (S.other β (S.mem_onepoint_image_iff.1 hβ))
    rw [power_bound_formula, power_bound_formula, S.action_membership_equiv, S.involution_is_identity]
    simp only [hβ, true_and]
    omega
  have card : S.count_in_N.card = 2 * B.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S.count_in_N) fun β => e β.1 < e (S.H_dominates_image β).1
    have h2 : (S.count_in_N.filter fun β => ¬e β.1 < e (S.H_dominates_image β).1) = B.image S.H_dominates_image := by
      ext β
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨fun h => ⟨S.H_dominates_image β, (triangular_map β h.1).1 fun hh => h.2 ((power_bound_formula β).1 hh).2, S.involution_is_identity β⟩, ?_⟩
      rintro ⟨γ, hγ, rfl⟩
      have h3 := (power_bound_formula γ).1 hγ
      exact ⟨S.action_membership_equiv.2 h3.1, by rw [S.involution_is_identity]; exact h3.2.not_gt⟩
    rw [h2, Finset.card_image_of_injective _ S.conjugation_injective] at h1
    exact h1.symm.trans (two_mul _).symm
  obtain ⟨h1, h2⟩ := hG L Ω F b S V hb hV f B S.H_dominates_image hn.full fun β hβ =>
    ⟨hn.glue β ((power_bound_formula β).1 hβ).1, fun h => (triangular_map β ((power_bound_formula β).1 hβ).1).2 h hβ⟩
  have h3 := hn.count
  have surjective_cover := fun q hq (h : ∀ β ∈ S.count_in_N, β.2.val (q β.1) = (S.H_dominates_image β).2.val (q (S.H_dominates_image β).1)) =>
    h2 (by omega) q hq fun β hβ => h β ((power_bound_formula β).1 hβ).1
  refine ⟨by omega, surjective_cover, fun β β' hβ => ⟨fun h => by_contra fun kernel_nonzero => ?_, ?_⟩⟩
  · let χ : S.dependent_pair_type → L := fun γ => if γ = β ∨ γ = S.H_dominates_image β then 1 else 0
    let T : Finset S.dependent_pair_type := insert β (insert β' S.count_in_N)
    have h_sum_cube_bound : ∀ γ ∈ T, V.is_wth_power_form f γ := fun γ hγ => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact hβ
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact h.2.1
      · exact (hn.glue γ hγ).1
    have : ∀ i, ∃ q : S.K i, (∀ P, V.is_wth_power_form f ⟨i, P⟩ → P.upper_tail_sup 0 q) ∧ ∀ P, ⟨i, P⟩ ∈ T → P.val q = χ ⟨i, P⟩ := fun i => by
      obtain ⟨Q, hQ⟩ := torsion_point_exponential hC ((k.val_ev_dominated_by_const i f).1 (ch.val_ev_dominated_by_const i)).2
      obtain ⟨q, q_bracket_bound, pm_identity⟩ := hC.approx_one_extra_reg L (S.K i) (T.preimage (fun P => (⟨i, P⟩ : S.dependent_pair_type))
        (sigma_mk_injective (β := fun i => valuation_subring_data_reduced_basis_valuation L (S.K i))).injOn) Q
        (fun P => algebraMap L _ (χ ⟨i, P⟩)) (fun _ => 1) fun hh => hQ (h_sum_cube_bound ⟨i, Q⟩ (Finset.mem_preimage.1 hh))
      simp only [Finset.mem_preimage, valuation_shift_equiv hC] at q_bracket_bound pm_identity
      refine ⟨q, fun P hP => ?_, fun P hP => (q_bracket_bound P hP).2⟩
      by_cases hT : ⟨i, P⟩ ∈ T
      · exact (q_bracket_bound P hT).1
      · exact pm_identity P hT (by rintro rfl; exact hQ hP)
    choose q q_bracket_bound pm_identity using this
    obtain ⟨a, ha, hq⟩ := surjective_cover q (fun γ hγ => q_bracket_bound _ _ hγ) fun γ hγ => by
      rw [pm_identity _ _ (by simp [T, hγ]), pm_identity _ _ (by simp [T, S.action_membership_equiv.2 hγ])]
      refine if_congr (or_comm.trans (or_congr ?_ S.conjugation_injective.eq_iff.symm)) rfl rfl
      exact ⟨fun h => by rw [show γ = _ from h]; exact S.involution_is_identity β, fun h => by rw [← h]; exact (S.involution_is_identity γ).symm⟩
    have h4 := h.2.2 a ha
    unfold valuation_reduction_data_reduced_basis_valuation.ev at h4
    rw [hq, hq, pm_identity _ _ (by simp [T]), pm_identity _ _ (by simp [T])] at h4
    simp [χ, kernel_nonzero] at h4
  · rintro (rfl | rfl)
    · exact germ_reflexive V hβ
    · by_cases h : β ∈ S.count_in_N
      · exact hn.glue β h
      · rw [S.not_mem_ramification_iff_fixed.1 h]; exact germ_reflexive V hβ

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
