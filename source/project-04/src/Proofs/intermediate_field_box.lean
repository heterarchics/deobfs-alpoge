import Proofs.valuation_submodule_constructions
import Proofs.span_power_finiteness

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.intermediate_field_existence.C
open IntermediateField Set Module Submodule Filter

theorem existence_filtered_submodule_chain (existence_of_intermediate_field_with_box_intermediate_field_valuation_2 : transcendence_main_conjectures.C.existence_of_intermediate_field_with_box_valuation_submodule_constructions) (valuation_membership_combination : derivation_approximation_framework.box_closure_properties) : transcendence_main_conjectures.C.frequently_rank_product_bound := by
  intro k K _ _ _ _ fg g n e U τ monic_polynomial_eval _ g1 t0 and_of_pred h
  refine chain_property valuation_membership_combination (c := 2 ^ (2 * (n + 2) ^ 2)) (by positivity) t0 and_of_pred h (fun F _ _ _ _ d descend_2 g e d0 => ?_) n k le_rfl g e 1 0 1 0 one_pos one_pos le_rfl
    ((valuation_membership_combination k k K _ _).1 (by rw [pow_zero]; exact one_ne_zero)) (by simp) (fun i _ _ => ?_) fun z => (z rfl).elim
  · have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    have f1 : derivation_approximation_framework.field_extension_finitely_generated F K := by
      obtain ⟨s, hs⟩ := fg
      have : (⊤ : IntermediateField k K) ≤ (adjoin F (s : Set K)).restrictScalars k := hs.ge.trans (adjoin_le_iff.2 (subset_adjoin F _))
      exact ⟨s, eq_top_iff.2 fun x _ => this IntermediateField.mem_top⟩
    have f2 : (span F (U : Set K)).FG := by
      obtain ⟨s, rfl⟩ := monic_polynomial_eval
      exact ⟨s, (span_span_of_tower k F _).symm⟩
    obtain ⟨F', ne, g', j, ring_int_embedding, T, valuation_subring_integral, j', aeval_ring_hom_transcendence_composite_result, N, cn, b, l⟩ := existence_of_intermediate_field_with_box_intermediate_field_valuation_2 F K f1 g d e d0 _ f2 (derivation_approximation_framework.transcendence_degree_bounds.property_preserved_under_enlargement g1 subset_span)
    have iterated_ratio_product : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ring_int_embedding.ne'
    refine ⟨F', ne, g', j, ring_int_embedding, T / j, by positivity, ?_, j * j', Nat.mul_pos ring_int_embedding aeval_ring_hom_transcendence_composite_result, N, Nat.pos_of_ne_zero fun z => (Nat.mul_pos valuation_subring_integral aeval_ring_hom_transcendence_composite_result).not_ge (l.trans_eq (by rw [z, mul_zero])), b, ?_⟩
    · rintro E q t _ i0 ⟨i, rfl⟩
      have a := cn E q t i (Nat.pos_of_mul_pos_left i0)
      rw [← pow_mul, span_power_commutes, derivation_approximation_framework.rank_in_subset, span_span_of_tower] at a
      rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ iterated_ratio_product, derivation_approximation_framework.rank_in_subset, derivation_approximation_framework.rank_in_subset]
      exact_mod_cast a
    · rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ iterated_ratio_product]
      exact_mod_cast l.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
  · rw [Finset.Ico_self, Finset.prod_empty, one_mul, derivation_approximation_framework.rank_in_subset, span_eq]
end transcendence_main_conjectures.intermediate_field_existence.C
