import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : galois_frame_structure L} {V : valuation_reduction_data_reduced_basis_valuation F S} {β : S.dependent_pair_type}

theorem integral_lt_one_implies_integral_point (hV : compatible_valuation_axioms b V) {a : F} (h : V.v β.1 a < 1) : V.divisibility_at_point β a :=
  ⟨h.le, Or.inl ((hV.extend_valuation_zero _ _ h.le).2 h)⟩

theorem integral_point_implies_bounded {a : F} (h : V.divisibility_at_point β a) : V.is_wth_power_form a β := β.2.val_mono_valuation_algebraic_properties_3 (by norm_num) h.2

theorem relation_iff_vanishing (hC : conjecture_bundle_reduced_basis_valuation) {a : F} : V.divisibility_at_point β a ↔ V.v β.1 a ≤ 1 ∧ V.is_wth_power_form a β ∧ V.ev β a = 0 :=
  ⟨fun h => ⟨h.1, integral_point_implies_bounded h, (β.2.val_eq_zero_iff_nonunit hC (integral_point_implies_bounded h)).2 h.2⟩,
    fun h => ⟨h.1, (β.2.val_eq_zero_iff_nonunit hC h.2.1).1 h.2.2⟩⟩

theorem integral_point_add (hC : conjecture_bundle_reduced_basis_valuation) (hV : compatible_valuation_axioms b V) {a a' : F} (h : V.divisibility_at_point β a) (h' : V.divisibility_at_point β a') :
    V.divisibility_at_point β (a + a') :=
  ⟨hV.v_add_le_one h.1 h'.1, by rw [hV.cast_zmod_add _ _ _ h.1 h'.1]; exact hC.multiplicative_to_additive_valuation _ _ _ _ _ _ h.2 h'.2⟩

theorem integral_point_sub (hC : conjecture_bundle_reduced_basis_valuation) (hV : compatible_valuation_axioms b V) {a a' : F} (h : V.divisibility_at_point β a) (h' : V.divisibility_at_point β a') :
    V.divisibility_at_point β (a - a') :=
  ⟨hV.v_sub_le_one h.1 h'.1, by rw [hV.red_sub h.1 h'.1]; exact β.2.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation h.2 h'.2⟩

theorem integral_point_mul (hC : conjecture_bundle_reduced_basis_valuation) (hV : compatible_valuation_axioms b V) {a a' : F} (h : V.divisibility_at_point β a) (h1 : V.v β.1 a' ≤ 1)
    (h2 : V.is_wth_power_form a' β) : V.divisibility_at_point β (a * a') :=
  ⟨hV.val_mul_le_one h.1 h1, by rw [hV.cast_zmod_mul _ _ _ h.1 h1]; simpa using β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h.2 h2⟩

theorem algebra_map_integral_point_conditions (hC : conjecture_bundle_reduced_basis_valuation) (hb : rank_one_valuation_extension L b) (hV : compatible_valuation_axioms b V) {c : Ω} (hc : b c ≤ 1) :
    V.v β.1 (algebraMap Ω F c) ≤ 1 ∧ V.is_wth_power_form (algebraMap Ω F c) β := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  refine ⟨by rwa [hV.ext], ?_⟩
  unfold valuation_reduction_data_reduced_basis_valuation.is_wth_power_form
  rw [hV.red_algebraMap_omega (hb.sum_log_terms_bounded l) hl]
  exact β.2.zero_algebraMap hC.trivial_on_base l

theorem germ_approx_add (hC : conjecture_bundle_reduced_basis_valuation) (hV : compatible_valuation_axioms b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.is_wth_power_form a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.is_wth_power_form a' β) : V.v β.1 (a + a') ≤ 1 ∧ V.is_wth_power_form (a + a') β :=
  ⟨hV.v_add_le_one h.1 h'.1, by
    unfold valuation_reduction_data_reduced_basis_valuation.is_wth_power_form; rw [hV.cast_zmod_add _ _ _ h.1 h'.1]; exact hC.multiplicative_to_additive_valuation _ _ _ _ _ _ h.2 h'.2⟩

theorem size_bound_mul (hC : conjecture_bundle_reduced_basis_valuation) (hV : compatible_valuation_axioms b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.is_wth_power_form a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.is_wth_power_form a' β) : V.v β.1 (a * a') ≤ 1 ∧ V.is_wth_power_form (a * a') β :=
  ⟨hV.val_mul_le_one h.1 h'.1, by
    unfold valuation_reduction_data_reduced_basis_valuation.is_wth_power_form; rw [hV.cast_zmod_mul _ _ _ h.1 h'.1]; simpa using β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h.2 h'.2⟩

theorem algebra_map_integral_iff (hC : conjecture_bundle_reduced_basis_valuation) (hb : rank_one_valuation_extension L b) (hV : compatible_valuation_axioms b V) {c : Ω} :
    V.divisibility_at_point β (algebraMap Ω F c) ↔ b c < 1 := by
  refine ⟨fun h => ?_, fun h => integral_lt_one_implies_integral_point hV (by rwa [hV.ext])⟩
  obtain ⟨l, hl⟩ := hb.residue c (by simpa [hV.ext] using h.1)
  have h2 := h.2
  rw [hV.red_algebraMap_omega (hb.sum_log_terms_bounded l) hl] at h2
  simpa [β.2.valuation_algebra_map_one_iff_zero hC.trivial_on_base h2] using hl

theorem not_valuation_gt_one (hC : conjecture_bundle_reduced_basis_valuation) (hb : rank_one_valuation_extension L b) (hV : compatible_valuation_axioms b V) : ¬V.divisibility_at_point β 1 := by
  simpa using (algebra_map_integral_iff (β := β) (c := 1) hC hb hV).not

theorem size_bound_inv (hC : conjecture_bundle_reduced_basis_valuation) (hV : compatible_valuation_axioms b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.is_wth_power_form a β) (h' : ¬V.divisibility_at_point β a) :
    a ≠ 0 ∧ V.v β.1 a = 1 ∧ V.v β.1 a⁻¹ ≤ 1 ∧ V.is_wth_power_form a⁻¹ β := by
  have h1 : V.v β.1 a = 1 := le_antisymm h.1 (not_lt.1 fun hh => h' (integral_lt_one_implies_integral_point hV hh))
  have h0 : V.red β.1 a ≠ 0 := (hV.red_ne_zero_iff_val_eq_one h.1).1 h1
  refine ⟨by rintro rfl; simp at h1, h1, by simp [h1], ?_⟩
  unfold valuation_reduction_data_reduced_basis_valuation.is_wth_power_form
  rw [hV.red_inv_val_eq_one h1]
  refine β.2.integral_inv_of_unit_residue hC h0 ?_
  have h2 := (β.2.iff_le_valuation h0).1 h.2
  have h3 : ¬(1 ≤ β.2.to_fin_conversion (V.red β.1 a)) := fun hh => h' ⟨h.1, Or.inr hh⟩
  omega

theorem valuation_eq_one_implies_gt (hC : conjecture_bundle_reduced_basis_valuation) (hV : compatible_valuation_axioms b V) {a : F} (h : V.v β.1 a = 1) (h' : ¬V.is_wth_power_form a β) : V.divisibility_at_point β a⁻¹ := by
  have h0 : V.red β.1 a ≠ 0 := (hV.red_ne_zero_iff_val_eq_one h.le).1 h
  refine ⟨by simp [h], Or.inr ?_⟩
  rw [hV.red_inv_val_eq_one h, β.2.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio h0]
  have : ¬(0 ≤ β.2.to_fin_conversion (V.red β.1 a)) := fun hh => h' (Or.inr hh)
  omega

theorem approximation_by_eval (hC : conjecture_bundle_reduced_basis_valuation) (hb : rank_one_valuation_extension L b) (hV : compatible_valuation_axioms b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.is_wth_power_form a β) :
    V.divisibility_at_point β (a - card_le_pow_self Ω (V.ev β a)) := by
  have h1 : V.v β.1 (card_le_pow_self Ω (V.ev β a) : F) ≤ 1 := by rw [hV.ext]; exact hb.sum_log_terms_bounded _
  refine ⟨hV.v_sub_le_one h.1 h1, ?_⟩
  rw [hV.red_sub h.1 h1, hV.extend_valuation_algebra_map]
  exact β.2.val_reduction_step hC h.2

theorem valuation_shift_iff_lt (hC : conjecture_bundle_reduced_basis_valuation) (hb : rank_one_valuation_extension L b) (hV : compatible_valuation_axioms b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.is_wth_power_form a β)
    (c : Ω) : V.divisibility_at_point β (a - algebraMap Ω F c) ↔ b (c - algebraMap L Ω (V.ev β a)) < 1 := by
  rw [← algebra_map_integral_iff (β := β) hC hb hV, map_sub]
  have h1 := approximation_by_eval hC hb hV h
  exact ⟨fun h2 => by simpa using integral_point_sub hC hV h1 h2, fun h2 => by simpa using integral_point_sub hC hV h1 h2⟩

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
