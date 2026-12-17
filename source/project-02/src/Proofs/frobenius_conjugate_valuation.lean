import Proofs.valuation_reduction_bounds
import Proofs.valuation_scaling_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem frobenius_conjugate_characterization {L : Type} [Field L] (S : galois_frame_structure L) {β : S.dependent_pair_type} (hβ : β ∈ S.count_in_N) (h : S.val (S.H_dominates_image β).1 = 2) :
    S.tail_span β ∈ S.count_in_N ∧ S.tail_span β ≠ β ∧ ∀ γ ∈ S.count_in_N, γ.1 = (S.H_dominates_image β).1 ↔ γ = S.H_dominates_image β ∨ γ = S.H_dominates_image (S.tail_span β) := by
  have ex : ∃ β' ∈ S.count_in_N, β' ≠ β ∧ (S.H_dominates_image β').1 = (S.H_dominates_image β).1 := by
    obtain ⟨γ, h1, h2⟩ := Finset.exists_mem_ne (show 1 < S.val (S.H_dominates_image β).1 by omega) (S.H_dominates_image β)
    exact ⟨S.H_dominates_image γ, S.action_membership_equiv.mpr (Finset.mem_filter.mp h1).1, fun e => h2 (by rw [← e, S.involution_is_identity]),
      by rw [S.involution_is_identity]; exact (Finset.mem_filter.mp h1).2⟩
  obtain ⟨f1, f2, parametric_hypotheses_imply_cardinality_bound⟩ := ex.choose_spec
  rw [show ex.choose = S.tail_span β from (dif_pos ex).symm] at f1 f2 parametric_hypotheses_imply_cardinality_bound
  have e : ({S.H_dominates_image β, S.H_dominates_image (S.tail_span β)} : Finset S.dependent_pair_type) = S.count_in_N.filter fun γ => γ.1 = (S.H_dominates_image β).1 := by
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)) ?_
    · exact Finset.mem_filter.mpr ⟨S.action_membership_equiv.mpr hβ, rfl⟩
    · exact Finset.mem_filter.mpr ⟨S.action_membership_equiv.mpr f1, parametric_hypotheses_imply_cardinality_bound⟩
    · rw [Finset.card_pair fun e => f2 (S.conjugation_injective e).symm]
      exact h.le
  exact ⟨f1, f2, fun γ hγ => by simpa [hγ] using (Finset.ext_iff.mp e γ).symm⟩

theorem instance_valuation_implication_chain_3 : hypotheses_solution_implies_main := by
  intro hC hA L _ S
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := hA L S
  refine ⟨a1, a2, a3, fun β hβ h => ?_, fun hS β hβ => ?_, a_le_t_minus_invR_times_J_with_Q, fun S' I => ?_⟩
  · obtain ⟨f1, f2, parametric_hypotheses_imply_cardinality_bound⟩ := frobenius_conjugate_characterization S hβ h
    have tt := (parametric_hypotheses_imply_cardinality_bound _ (S.action_membership_equiv.mpr f1)).mpr (.inr rfl)
    exact ⟨f1, f2, (S.conjugation_injective ((((frobenius_conjugate_characterization S f1 (tt ▸ h)).2.2 _ (S.action_membership_equiv.mpr hβ)).mp
      tt.symm).resolve_left fun e => f2 (S.conjugation_injective e).symm)).symm, parametric_hypotheses_imply_cardinality_bound⟩
  · have shift_two_2 := S.action_membership_equiv.mpr hβ
    have h1 := hS.2 β hβ
    have h2 := (hS.1 β.1).1
    simp only [galois_frame_structure.two_element_finset, Finset.mem_filter, hβ, shift_two_2, true_and]
    refine ⟨by omega, fun h => ?_⟩
    have d0 : S.d (S.H_dominates_image β).1 = 0 := by
      have := (hS.1 (S.H_dominates_image β).1).1
      omega
    have v2 : S.val (S.H_dominates_image β).1 = 2 := by
      have := a1 (S.H_dominates_image β).1
      rw [d0, (hS.1 _).2 d0] at this
      omega
    obtain ⟨f1, -, parametric_hypotheses_imply_cardinality_bound⟩ := frobenius_conjugate_characterization S hβ v2
    have degree_triple := S.action_membership_equiv.mpr f1
    exact ⟨v2, f1, S.involution_is_identity (S.tail_span β) ▸ (hS.2 _ degree_triple).mp ((parametric_hypotheses_imply_cardinality_bound _ degree_triple).mpr (.inr rfl) ▸ d0)⟩
  have bij : Function.Bijective I.single_element :=
    have tb := fun i => valuation_subring_data_reduced_basis_valuation.valuation_map_bijective_reduced_basis_valuation ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩
    ⟨I.π.injective.sigma_map (β₂ := fun i => valuation_subring_data_reduced_basis_valuation L (S'.K i)) fun i => (tb i).1,
      I.π.surjective.sigma_map (β₂ := fun i => valuation_subring_data_reduced_basis_valuation L (S'.K i)) fun i => (tb i).2⟩
  refine ⟨bij, fun h => ?_⟩
  have nd : ∀ β, I.single_element β ∈ S'.count_in_N ↔ β ∈ S.count_in_N := fun β => by
    rw [S.mem_onepoint_image_iff, S'.mem_onepoint_image_iff, ← h, bij.1.ne_iff]
  refine ⟨nd, fun i => ?_⟩
  have g := (hC.frame_preserves _ _ _ ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩).2
  have v : S'.val (I.π i) = S.val i := (Finset.card_bijective _ bij fun β => by
    rw [Finset.mem_filter, Finset.mem_filter, nd]
    exact and_congr_right' I.π.injective.eq_iff.symm).symm
  exact ⟨by rw [(hA L S').1, a1, g, v], v, g⟩

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
