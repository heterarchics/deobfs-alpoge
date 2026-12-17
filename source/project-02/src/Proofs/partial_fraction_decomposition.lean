import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root
import Proofs.valuation_residue_approximation

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem partial_fraction_decomposition_main_valuation_residue_field_approximation : partial_fraction_decomposition_chain := by
  intro hC hG hK h_module_ext L Ω F _ _ _ _ _ _ b S V hb hV f l hf
  have k := hK L Ω F b S V hb hV
  have ch := h_module_ext L Ω F b S V hb hV f hf
  have sh : ∀ w, valuation_subring_condition_Frame b w (f - card_le_pow_self Ω l) ↔ valuation_subring_condition_Frame b w f := fun w =>
    ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.sum_log_terms_bounded l), fun h => by
      simpa [sub_eq_add_neg] using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.sum_log_terms_bounded (-l))⟩
  have hf' : solution_completeness b V.v (f - card_le_pow_self Ω l)⁻¹ := fun w => by
    rw [← hf w, ← sh]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := h_module_ext L Ω F b S V hb hV _ hf'
  have u1 : ∀ i, V.v i (f - card_le_pow_self Ω l) = 1 := fun i => ((hG L Ω F b hb _ _).2 ((sh _).2 (ch.val_ev_dominated_by_const i))).1
  have r1 : ∀ i, V.red i (f - card_le_pow_self Ω l) = V.red i f - algebraMap L _ l := fun i => by
    rw [hV.red_sub (ch.self.2 i) (by rw [hV.ext]; exact hb.sum_log_terms_bounded l), hV.extend_valuation_algebra_map]
  have poly_f : ∀ i, V.red i f - algebraMap L _ l ≠ 0 := fun i => sub_ne_zero.2 (((k.val_ev_dominated_by_const i f).1 (ch.val_ev_dominated_by_const i)).2 l)
  have p1 : ∀ β, V.is_wth_power_form (f - card_le_pow_self Ω l)⁻¹ β ↔ ¬(V.is_wth_power_form f β ∧ V.ev β f = l) := fun β => by
    unfold valuation_reduction_data_reduced_basis_valuation.is_wth_power_form valuation_reduction_data_reduced_basis_valuation.ev
    rw [hV.red_inv_val_eq_one (u1 _), r1, ← valuation_shift_equiv hC, ← valuation_inverse_equiv_valuation_residue_field_approximation hC _ (poly_f _), not_not]
  refine ⟨hf', fun β => ⟨p1 β, ?_⟩, fun β β' h hl => ?_⟩
  · unfold valuation_reduction_data_reduced_basis_valuation.is_wth_power_form valuation_reduction_data_reduced_basis_valuation.ev
    rw [← valuation_shift_equiv hC, map_zero, sub_zero, hV.red_inv_val_eq_one (u1 _), r1, ← valuation_inverse_equiv_valuation_residue_field_approximation hC _ (inv_ne_zero (poly_f _)), inv_inv,
      valuation_shift_zero hC]
  · have hl' : V.ev β' f ≠ l := h.2.2 f ch.self ▸ hl
    refine ⟨(p1 β).2 fun hh => hl hh.2, (p1 β').2 fun hh => hl' hh.2, fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := valuation_divisibility_bound_valuation_residue_field_approximation hC (sub_ne_zero.2 (ch.frame_element_membership _)) ha.1
    have hp : ∀ i, V.v i ((f - card_le_pow_self Ω l) ^ n) ≤ 1 := fun i => by simp [u1]
    have e : ∀ γ, V.is_wth_power_form f γ → V.ev γ f ≠ l → V.ev γ (a * (f - card_le_pow_self Ω l) ^ n) = V.ev γ a * (V.ev γ f - l) ^ n :=
      fun γ h1 h2 => by
        have h3 := (valuation_shift_zero hC γ.2 _ l).2 h1
        unfold valuation_reduction_data_reduced_basis_valuation.ev
        rw [hV.cast_zmod_mul _ _ _ (ha.2 _) (hp _), hV.red_pow_nat (u1 _).le, r1, γ.2.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base
          hC.val_residue_approx (ch'.reg a ha γ ((p1 γ).2 fun hh => h2 hh.2)) (γ.2.place_vanishes_at_power hC h3 n), γ.2.ring_hom_preserves_pow_discriminant_height_main hC h3,
          γ.2.val_subtraction hC h1 (γ.2.zero_algebraMap hC.trivial_on_base l), γ.2.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
    have := h.2.2 _ ⟨fun x hx => hn x ((valuation_shift_zero hC x f _).2 hx), fun i => hV.val_mul_le_one (ha.2 i) (hp i)⟩
    rw [e β h.1 hl, e β' h.2.1 hl', h.2.2 f ch.self] at this
    exact mul_right_cancel₀ (pow_ne_zero _ (sub_ne_zero.2 hl')) this

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
