import Proofs.martingale_pair_orthogonality
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem root_element_characterization (hK : skeleton_axioms) {L : Type} [Field L] {S : galois_frame_structure L} {β : S.dependent_pair_type} (hβ : β ∈ S.count_in_N)
    (h : S.val (S.H_dominates_image β).1 ≤ 2) {γ : S.dependent_pair_type} (hγ : γ ∈ S.count_in_N) (e : γ.1 = (S.H_dominates_image β).1) :
    γ = S.H_dominates_image β ∨ γ = S.H_dominates_image (S.tail_span β) := by
  rcases h.eq_or_lt with h | h
  · exact (((hK L S).2.2.2.1 β hβ h).2.2.2 γ hγ).mp e
  · exact .inl (Finset.card_le_one.mp (Nat.le_of_lt_succ h) _ (Finset.mem_filter.mpr ⟨hγ, e⟩) _
      (Finset.mem_filter.mpr ⟨S.action_membership_equiv.mpr hβ, rfl⟩))

theorem main_implication_chain_5_valuation_chart_existence : prop_implication_chain_5 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2
  have hC := G.def_X
  have hV := hM.tocompatible_valuation_axioms
  have hM' := K.fill L Ω F t hB X b S M hM
  have A : ∀ a, (∀ x, M.involution_group (S.H_dominates_image β).1 x → x.upper_tail_sup 0 a) → M.v β.1 a ≤ 1 → M.v (S.tail_span β).1 a ≤ 1 →
      M.v (S.H_dominates_image β).1 a ≤ 1 → ∀ γ : S.dependent_pair_type, γ.1 = (S.H_dominates_image β).1 → a ∈ M.computable_with_exp_bound γ := by
    intro a h1 h3 h4 h5 γ e
    refine ⟨fun x hx => h1 x ⟨γ, e, hx⟩, e ▸ h5, ?_⟩
    by_cases hγ : γ ∈ S.count_in_N
    · rcases root_element_characterization K.skel hβ h2 hγ e with rfl | rfl <;> rwa [S.involution_is_identity]
    · rwa [S.not_mem_ramification_iff_fixed.mp hγ, e]
  intro a h1 h3 h4
  refine A a h1 h3 h4 (not_lt.mp fun h => ?_)
  obtain ⟨c, -, hc⟩ := hM'.exists_scaling_unit_val (S.H_dominates_image β).1 (a := a) fun e => by simp [e] at h
  have c1 : b.1 c < 1 := not_le.mp fun h' => (one_lt_mul_of_le_of_lt h' h).ne' (hV.val_smul_valuation_order_reduction _ c a ▸ hc)
  have lt : ∀ i, M.v i a ≤ 1 → M.v i (c • a) < 1 := fun i h => hV.val_smul_valuation_order_reduction i c a ▸ mul_lt_one_of_lt_of_le c1 h
  have B := A (c • a) (fun x hx => Algebra.smul_def c a ▸ x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (x.zero_algebraMap hC.trivial_on_base c) (h1 x hx))
    (lt _ h3).le (lt _ h4).le hc.le
  obtain ⟨l, hl⟩ := hC.valuation_ring_implies_base_2 L _ (M.red (S.H_dominates_image β).1 (c • a)) fun P => (hM'.value ⟨_, P⟩ _ (B _ rfl)).1
  have v := hM'.red_residue_map_compat b.2.1 (M.module_map_invariance β ▸ B _ rfl)
  rw [(hV.extend_valuation_zero _ _ (lt _ h3).le).mpr (lt _ h3), (β.2.val_eq_zero_iff_nonunit hC (.inl rfl)).mpr (.inl rfl), hl,
    valuation_subring_data_reduced_basis_valuation.val_algebraMap_eq_id _ hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx] at v
  exact (hV.red_ne_zero_iff_val_eq_one hc.le).mp hc (by rw [hl, ← v, map_zero])

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
