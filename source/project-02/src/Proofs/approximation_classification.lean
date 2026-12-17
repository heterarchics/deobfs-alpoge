import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem approximation_classification_implies_proof : approximation_classification_chain := by
  intro hC hG h_module_ext hAv L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have ch := h_module_ext L Ω F b S V hb hV f hf
  obtain ⟨R, hR⟩ := ch.ring
  have key : ∀ (E : Type) [Field E] [Algebra Ω E] (w : Valuation E ℝ≥0) (ψ : F → E),
      (∀ c, w (algebraMap Ω E c) = b c) → (∀ c, ψ (algebraMap Ω F c) = algebraMap Ω E c) →
      (∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, ψ (a + a') = ψ a + ψ a' ∧ ψ (a * a') = ψ a * ψ a') →
      (∀ a ∈ V.A Ω f, ∃ l : L, w (ψ a - card_le_pow_self Ω l) < 1) →
        ∃ β, V.is_wth_power_form f β ∧ ∀ a ∈ V.A Ω f, w (ψ a - card_le_pow_self Ω (V.ev β a)) < 1 := by
    intro E _ _ w ψ hw hc hψ h
    choose! φ hφ using h
    have cl : ∀ l : L, w (card_le_pow_self Ω l) ≤ 1 := fun l => by rw [hw]; exact hb.sum_log_terms_bounded l
    have valuation_subalgebra_well_defined : ∀ a ∈ V.A Ω f, ∀ l : L, w (ψ a - card_le_pow_self Ω l) < 1 → φ a = l := fun a ha l h => by_contra fun kernel_nonzero => by
      have := w.map_sub_lt h (hφ a ha)
      rw [sub_sub_sub_cancel_left, ← map_sub, ← map_sub, hw, hb.const _ (sub_ne_zero.2 kernel_nonzero)] at this
      exact lt_irrefl _ this
    suffices ∃ β, V.is_wth_power_form f β ∧ ∀ a ∈ V.A Ω f, V.ev β a = φ a from
      this.imp fun β h => ⟨h.1, fun a ha => by rw [h.2 a ha]; exact hφ a ha⟩
    refine hAv L Ω F b S V hb hV f φ hf (fun a ha a' ha' => ⟨valuation_subalgebra_well_defined _ (hR ▸ R.add_mem (x := a) (y := a')
      (hR.ge ha) (hR.ge ha')) _ ?_, valuation_subalgebra_well_defined _ (hR ▸ R.mul_mem (x := a) (y := a') (hR.ge ha) (hR.ge ha')) _ ?_⟩)
      fun c l h => valuation_subalgebra_well_defined _ (ch.const c (hb.le_of_tendsto_const h)) _ (by rwa [hc, ← map_sub, hw])
    · convert w.map_add_lt (hφ a ha) (hφ a' ha') using 2
      simp only [(hψ a ha a' ha').1, card_le_pow_self, map_add]; ring
    · have h1 : w (ψ a') ≤ 1 := by simpa using w.map_add_le (hφ a' ha').le (cl (φ a'))
      have h2 : w ((ψ a - card_le_pow_self Ω (φ a)) * ψ a') < 1 := by
        rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hφ a ha) h1
      have h3 : w ((ψ a' - card_le_pow_self Ω (φ a')) * card_le_pow_self Ω (φ a)) < 1 := by
        rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hφ a' ha') (cl _)
      convert w.map_add_lt h2 h3 using 2
      simp only [(hψ a ha a' ha').2, card_le_pow_self, map_mul]; ring
  refine ⟨fun x hx h => ?_, fun w hw h => ?_⟩
  · obtain ⟨β, hβ, h⟩ := key Ω b x.val (fun _ => rfl) (x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx)
      (fun a ha a' ha' => ⟨x.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (ha.1 x hx) (ha'.1 x hx),
        x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (ha.1 x hx) (ha'.1 x hx)⟩)
      fun a ha => hb.residue _ (ch.point a ha x hx h)
    exact ⟨β, hβ, hx, h⟩
  · by_cases h1 : ∃ l : L, w (f - card_le_pow_self Ω l) < 1
    · obtain ⟨l, hl⟩ := h1
      exact Or.inr (key F w id hw (fun _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩) fun a ha => (ch.val a ha w hw h).2 l hl)
    · exact Or.inl ((hf w).1 (((hG L Ω F b hb w f).1 hw).2 ⟨h, fun l hl => h1 ⟨l, hl⟩⟩))

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
