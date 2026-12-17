module
public import Proofs.derivation_valuation_extension_4

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.main_implication_framework

variable {M : Type} [Field M] [CharZero M] {O : ValuationSubring M}

theorem derivation_extension_property_derivation_valuation_extension.trans {K₀ K₁ K₂ : IntermediateField ℚ M} (h₀₁ : derivation_extension_property_derivation_valuation_extension O K₀ K₁) (h₁₂ : derivation_extension_property_derivation_valuation_extension O K₁ K₂)
    (hle : K₀ ≤ K₁) : derivation_extension_property_derivation_valuation_extension O K₀ K₂ := by
  intro Ξ h_stabilizer_3
  obtain ⟨orthogonal_pair_2, h_witness_16, h₁⟩ := h₁₂ Ξ h_stabilizer_3
  obtain ⟨finite_subset_k0, h_all_in_k0_2, h₀⟩ := h₀₁ orthogonal_pair_2 h_witness_16
  refine ⟨finite_subset_k0, h_all_in_k0_2, fun strict D hD => ?_⟩
  obtain ⟨D₁, obtain_extra, hb₁⟩ := h₀ strict D hD
  obtain ⟨D₂, d_bound, hb₂⟩ := h₁ strict D₁ hb₁
  exact ⟨D₂, fun x hx => (d_bound x (hle hx)).trans (obtain_extra x hx), hb₂⟩

def algebraic_closure_restrict (K : IntermediateField ℚ M) : IntermediateField ℚ M :=
  (algebraicClosure K M).restrictScalars ℚ

theorem mem_algebraic_closure_iff_is_algebraic_derivation_valuation_extension {K : IntermediateField ℚ M} {x : M} : x ∈ algebraic_closure_restrict K ↔ IsAlgebraic K x := by
  rw [algebraic_closure_restrict, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem le_algebraic_closure (K : IntermediateField ℚ M) : K ≤ algebraic_closure_restrict K := fun x hx =>
  mem_algebraic_closure_iff_is_algebraic_derivation_valuation_extension.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))

theorem algebraic_closure_is_alg_closed_derivation_valuation_extension [IsAlgClosed M] (K : IntermediateField ℚ M) : IsAlgClosed (algebraic_closure_restrict K) :=
  (IsAlgClosure.isAlgClosed (R := K) : IsAlgClosed (algebraicClosure K M))

theorem entropy_compatibility_under_algebraic_closure [IsAlgClosed M] (alg : algebraic_element_valuation_transfer) (h_rationals_in_o : ∀ q : ℚ, (q : M) ∈ O)
    (K : IntermediateField ℚ M) : derivation_extension_property_derivation_valuation_extension O K (algebraic_closure_restrict K) := by
  classical
  intro Ξ h_stabilizer_3
  choose! finite_subset_k0 h_all_in_k0_2 h using fun x (hx : x ∈ Ξ) => alg M O h_rationals_in_o K x (mem_algebraic_closure_iff_is_algebraic_derivation_valuation_extension.1 (h_stabilizer_3 x hx))
  refine ⟨Ξ.biUnion finite_subset_k0, fun g hg => ?_, fun strict D hD => ⟨D, fun _ _ => rfl, fun x hx =>
    h x hx strict D fun g hg => hD g (Finset.mem_biUnion.2 ⟨x, hx, hg⟩)⟩⟩
  obtain ⟨x, hx, hg⟩ := Finset.mem_biUnion.1 hg
  exact h_all_in_k0_2 x hx g hg

theorem main_result_implication_chain_three_hypotheses : main_implication_chain_3_derivation_valuation_extension := by
  intro alg simple M _ _ _ O h_rationals_in_o K₀
  classical
  have key : ∀ s : Finset M, ∃ L : IntermediateField ℚ M,
      K₀ ≤ L ∧ IsAlgClosed L ∧ (∀ x ∈ s, x ∈ L) ∧ derivation_extension_property_derivation_valuation_extension O K₀ L := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact ⟨algebraic_closure_restrict K₀, le_algebraic_closure K₀, algebraic_closure_is_alg_closed_derivation_valuation_extension K₀, by simp,
        entropy_compatibility_under_algebraic_closure alg h_rationals_in_o K₀⟩
    · intro x s _ ih
      obtain ⟨L, hKL, hL, hs, group_morphism_eq_of_hom_eq⟩ := ih
      have existence_n_tau : L ≤ L ⊔ IntermediateField.adjoin ℚ {x} := le_sup_left
      have hx : x ∈ L ⊔ IntermediateField.adjoin ℚ {x} :=
        (le_sup_right : IntermediateField.adjoin ℚ {x} ≤ L ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ x)
      refine ⟨algebraic_closure_restrict (L ⊔ IntermediateField.adjoin ℚ {x}),
        hKL.trans (existence_n_tau.trans (le_algebraic_closure _)), algebraic_closure_is_alg_closed_derivation_valuation_extension _, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact le_algebraic_closure _ hx
        · exact le_algebraic_closure _ (existence_n_tau (hs y hy))
      · exact (group_morphism_eq_of_hom_eq.trans (simple M O L hL x) hKL).trans (entropy_compatibility_under_algebraic_closure alg h_rationals_in_o _) (hKL.trans existence_n_tau)
  intro Ξ _
  obtain ⟨L, -, -, hs, group_morphism_eq_of_hom_eq⟩ := key Ξ
  exact group_morphism_eq_of_hom_eq Ξ hs

end bounded_height_framework.V.main_implication_framework
