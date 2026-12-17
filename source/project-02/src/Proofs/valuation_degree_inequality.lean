import Proofs.valuation_finitary_sum_properties
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module
open scoped NNReal Classical

private theorem valuation_zero_at_zero_valuation_residue_field_approximation {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (cl : conjecture_bundle_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) : P.val 0 = 0 := (P.val_eq_zero_iff_nonunit cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem nonzero_valued_implies_nonzero_argument {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    {P : valuation_subring_data_reduced_basis_valuation k F} {a : F} (h : P.to_fin_conversion a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_alt_zero_maps_to_zero

theorem degree_cardinality_inequality_hypotheses : degree_cardinality_inequality_conditional := by
  intro hC hG L Ω F _ _ _ _ _ _ b S V hb hV f R hf ⟨hreg, hap⟩
  have K := hC L Ω F b S V hb hV f hf
  let T : S.dependent_pair_type → Finset S.dependent_pair_type := fun β => (K.fin β).toFinset.erase β
  have mem : ∀ β γ, γ ∈ T β ↔ γ ≠ β ∧ V.affine_line_cover_data Ω f β γ := fun β γ => by simp [T]
  let π : S.dependent_pair_type → S.dependent_pair_type := fun γ => if h : ∃ β ∈ R, γ ∈ T β then h.choose else γ
  have := (hG L Ω F b S V hb hV f (R.biUnion T) π hf fun γ hγ => by
    have h := Finset.mem_biUnion.1 hγ
    have e : π γ = h.choose := dif_pos h
    obtain ⟨h1, h2⟩ := h.choose_spec
    rw [e]
    refine ⟨germ_symmetric ((mem _ _).1 h2).2, fun h3 => ?_⟩
    obtain ⟨β, hβ, h4⟩ := Finset.mem_biUnion.1 h3
    exact ((mem _ _).1 h4).1 (hap _ hβ _ h1 ((mem _ _).1 h4).2).symm).1
  rw [Finset.card_biUnion fun β hβ β' hβ' kernel_nonzero => Finset.disjoint_left.2 fun γ h h' =>
    kernel_nonzero (hap _ hβ _ hβ' (germ_transitive ((mem _ _).1 h).2 (germ_symmetric ((mem _ _).1 h').2)))] at this
  have e : ∑ β ∈ R, ((V.count_in_set Ω f β : ℤ) - 1) = ∑ β ∈ R, ((T β).card : ℤ) := Finset.sum_congr rfl fun β hβ => by
    have := Finset.card_erase_add_one ((K.fin β).mem_toFinset.2 (germ_reflexive V (hreg β hβ)))
    rw [valuation_reduction_data_reduced_basis_valuation.count_in_set, Set.ncard_eq_toFinset_card _ (K.fin β), ← this]
    push_cast
    ring
  rw [e]
  exact_mod_cast this

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
