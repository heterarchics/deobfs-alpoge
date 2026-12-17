import Proofs.valuation_chart_existence
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem approx (hC : conjecture_bundle_reduced_basis_valuation) {L : Type} [Field L] (S : galois_frame_structure L) (Z : Finset S.dependent_pair_type) (h : ∀ β : S.dependent_pair_type, S.K β.1)
    (n : S.dependent_pair_type → ℤ) : ∃ y : ∀ i, S.K i, ∀ β ∈ Z, β.2.upper_tail_sup (n β) (y β.1 - h β) := by
  choose y hy using fun i => hC.weak_approximation L (S.K i) 
    (Z.preimage (fun P => (⟨i, P⟩ : S.dependent_pair_type)) fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)
    (fun P => h ⟨i, P⟩) fun P => n ⟨i, P⟩
  exact ⟨y, fun β hβ => hy β.1 β.2 (Finset.mem_preimage.mpr hβ)⟩

theorem valuation_one_implies_value_eq (hC : conjecture_bundle_reduced_basis_valuation) {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (P : valuation_subring_data_reduced_basis_valuation k K)
    {a : K} {c : k} (h : P.upper_tail_sup 1 (a - algebraMap k K c)) : P.upper_tail_sup 0 a ∧ P.val a = c :=
  ⟨by simpa using hC.multiplicative_to_additive_valuation _ _ P 0 _ _ (P.val_mono_valuation_algebraic_properties_3 zero_le_one h) (P.zero_algebraMap hC.trivial_on_base c),
    P.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx h⟩

theorem opaque_implication_chain_3 : prop_separation := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β γ Z h1 h2
  have hC := G.def_X
  let c : S.dependent_pair_type → L := fun δ => if δ = γ ∨ δ = S.H_dominates_image γ then 1 else 0
  obtain ⟨y, hy⟩ := approx hC S (S.count_in_N ∪ (Z ∪ {β, γ})) (fun δ => algebraMap L _ (c δ)) fun _ => 1
  have hy' := fun δ h => valuation_one_implies_value_eq hC _ (hy δ h)
  have map_stab : ∀ δ, M.map_stab (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
    rw [reduction_problem_data.map_stab, inv_one, one_smul, hM.tocompatible_valuation_axioms.red_one_eq_one]
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) ∅ (Z ∪ {β, γ}) y
    (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩) (fun _ _ h => h.elim) (fun _ h => h.elim)
    (fun δ hδ => by
      rw [map_stab, map_stab, mul_one, mul_one, (hy' δ (Finset.mem_union_left _ hδ)).2,
        (hy' _ (Finset.mem_union_left _ (S.action_membership_equiv.mpr hδ))).2]
      refine ⟨(hy' δ (Finset.mem_union_left _ hδ)).1, if_congr ?_ rfl rfl⟩
      rw [S.conjugation_injective.eq_iff, S.conjugation_involutive_indexed_field_family_involution.eq_iff, or_comm, @eq_comm _ δ (S.H_dominates_image γ)])
    fun δ _ h => (hy' δ (Finset.mem_union_right _ (h.resolve_left id))).1
  simp only [one_smul, mul_one] at a1 a2
  refine ⟨a, fun i => (a1 i).1, fun δ h => ⟨?_, (a1 _).1, (a1 _).1⟩, ?_, ?_⟩
  · by_cases hδ : δ ∈ S.count_in_N
    · exact a2 δ hδ
    · exact a3 δ hδ (.inr (by simpa [or_comm, or_assoc] using h.resolve_left hδ))
  · rw [(a1 _).2, (hy' β (by simp)).2]
    exact if_neg fun h => h.elim h1.symm fun h => h2 (by rw [h, S.involution_is_identity])
  · rw [(a1 _).2, (hy' γ (by simp)).2]
    exact if_pos (.inl rfl)

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
