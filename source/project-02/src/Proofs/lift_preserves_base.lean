import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem lift_preserves_base_proposition : lift_preserves_property_d_prop := by
  intro hC hK h_module_ext L Ω F _ _ _ _ _ _ b S V hb hV X B f hT π hπ β
  have ch := h_module_ext L Ω F b S V hb hV f hT.full
  obtain ⟨p, hp, hA⟩ := hT.pole
  have hx : ∀ c, X.x - algebraMap Ω F c ≠ 0 := fun c h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  have hc : π.2 - π.1 ≠ 0 := sub_ne_zero.2 (Finset.mem_offDiag.1 hπ).2.2.symm
  have hbc : 0 < b (π.2 - π.1) := by simpa [pos_iff_ne_zero] using hc
  have hc' : algebraMap Ω F (π.2 - π.1) ≠ 0 := (_root_.map_ne_zero _).2 hc
  set c := π.2 - π.1 with h_c_def_4
  set h := cross_ratio_term X.x p π with hh
  have x_minus_base : h ∈ V.A Ω f := hA π hπ
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := div_ne_zero hc' (hx _)
  have hr : ∀ γ, V.is_wth_power_form f γ → V.v γ.1 h ≤ 1 ∧ V.is_wth_power_form h γ := fun γ hγ => ⟨x_minus_base.2 _, ch.reg h x_minus_base γ hγ⟩
  have key : ∀ e, affine_ratio_map X.x e (e + π.2 - π.1) * h = 1 - algebraMap Ω F ((e - p π) / c) * h := fun e => by
    have : e + π.2 - π.1 - e = c := by rw [h_c_def_4]; ring
    simp only [affine_ratio_map, this, hh, cross_ratio_term, ← h_c_def_4, map_div₀, map_sub (algebraMap Ω F) e]
    field_simp [hx (p π)]
    ring
  have hκ : ∀ e, b (e - π.1) ≤ b c → b ((e - p π) / c) ≤ 1 := fun e he => by
    rw [map_div₀, div_le_one₀ hbc]
    simpa using b.map_sub_le he (hp.valuation_pair_lex_order π hπ).le
  have property_downward : ∀ γ, V.is_wth_power_form f γ → ∀ e, b (e - π.1) ≤ b c → (V.divisibility_at_point γ (affine_ratio_map X.x e (e + π.2 - π.1)) ↔
      b (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) < 1) := fun γ hγ e he => by
    have h1 := integral_point_mul hC hV (approximation_by_eval hC hb hV (hr γ hγ)) (algebra_map_integral_point_conditions hC hb hV (hκ e he)).1
      (algebra_map_integral_point_conditions hC hb hV (hκ e he)).2
    rw [← algebra_map_integral_iff (β := γ) hC hb hV]
    have e1 : algebraMap Ω F (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) = affine_ratio_map X.x e (e + π.2 - π.1) * h +
        (h - card_le_pow_self Ω (V.ev γ h)) * algebraMap Ω F ((e - p π) / c) := by
      rw [key, map_sub, map_mul, map_one]; ring
    rw [e1]
    refine ⟨fun h2 => integral_point_add hC hV (integral_point_mul hC hV h2 (hr γ hγ).1 (hr γ hγ).2) h1, fun h2 => ?_⟩
    have h3 : V.divisibility_at_point γ (affine_ratio_map X.x e (e + π.2 - π.1) * h) := by simpa using integral_point_sub hC hV h2 h1
    have h4 : ¬V.divisibility_at_point γ h := fun h4 => not_valuation_gt_one (β := γ) hC hb hV (by
      have := integral_point_add hC hV h3 (integral_point_mul hC hV h4 (algebra_map_integral_point_conditions hC hb hV (hκ e he)).1 (algebra_map_integral_point_conditions hC hb hV (hκ e he)).2)
      rw [key] at this
      simpa [mul_comm] using this)
    have h5 := size_bound_inv hC hV (hr γ hγ) h4
    simpa [height_bound_with_discriminant_height_and_lattice_definitions] using integral_point_mul hC hV h3 h5.2.2.1 h5.2.2.2
  have out : ∀ γ, V.is_wth_power_form f γ → (V.divisibility_at_point γ (affine_ratio_map X.x π.1 π.2)⁻¹ ↔ V.ev γ h = 0) := fun γ hγ => by
    have drop_first_var_aeval := key π.1
    rw [add_sub_cancel_left] at drop_first_var_aeval
    have hd : affine_ratio_map X.x π.1 π.2 ≠ 0 := div_ne_zero (hx _) hc'
    have hk := hκ π.1 (by simp)
    have r1 : V.v γ.1 (affine_ratio_map X.x π.1 π.2 * h) ≤ 1 ∧ V.is_wth_power_form (affine_ratio_map X.x π.1 π.2 * h) γ := by
      have := germ_approx_add hC hV (algebra_map_integral_point_conditions (β := γ) (c := 1) hC hb hV (by simp))
        (size_bound_mul hC hV (algebra_map_integral_point_conditions (c := -((π.1 - p π) / c)) hC hb hV (by rwa [Valuation.map_neg])) (hr γ hγ))
      rw [drop_first_var_aeval]
      simpa only [map_one, map_neg, neg_mul, ← sub_eq_add_neg] using this
    refine ⟨fun h2 => ((relation_iff_vanishing hC).1 ?_).2.2, fun h2 => ?_⟩
    · simpa [hd] using integral_point_mul hC hV h2 r1.1 r1.2
    · have h3 : V.divisibility_at_point γ h := (relation_iff_vanishing hC).2 ⟨(hr γ hγ).1, (hr γ hγ).2, h2⟩
      have h4 : ¬V.divisibility_at_point γ (affine_ratio_map X.x π.1 π.2 * h) := fun h4 => not_valuation_gt_one (β := γ) hC hb hV (by
        have := integral_point_add hC hV h4 (integral_point_mul hC hV h3 (algebra_map_integral_point_conditions hC hb hV hk).1 (algebra_map_integral_point_conditions hC hb hV hk).2)
        rw [drop_first_var_aeval] at this
        simpa [mul_comm] using this)
      have h5 := size_bound_inv hC hV r1 h4
      have := integral_point_mul hC hV h3 h5.2.2.1 h5.2.2.2
      rwa [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ height_bound_with_discriminant_height_and_lattice_definitions, mul_one] at this
  refine ⟨fun β' hg => ⟨?_, fun e he => ?_⟩, fun y e hy hyx h_y_decomp heB he => ?_⟩
  · rw [out β hg.1, out β' hg.2.1, hg.2.2 h x_minus_base]; exact id
  · rw [property_downward β hg.1 e he, property_downward β' hg.2.1 e he, hg.2.2 h x_minus_base]; exact id
  · rw [property_downward β hy.1 e he]
    have hyh : y.upper_tail_sup 0 h := x_minus_base.1 y hy.2.1
    have e2 : h * (X.x - algebraMap Ω F (p π)) = algebraMap Ω F c := div_mul_cancel₀ _ (hx _)
    have eval_one_neg_three_sum_twelve : y.val h * (e - p π) = c := by
      have := congrArg y.val e2
      rwa [y.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hyh
        (y.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hyx (y.zero_algebraMap hC.trivial_on_base _)), y.val_subtraction hC hyx (y.zero_algebraMap hC.trivial_on_base _),
        y.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx, y.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx,
        h_y_decomp] at this
    have eval_one_plus_three_sum_twelve : 1 - (e - p π) / c * algebraMap L Ω (V.ev β h) =
        (y.val h - algebraMap L Ω (V.ev β h)) * ((e - p π) / c) := by
      rw [sub_mul, ← mul_div_assoc, eval_one_neg_three_sum_twelve, div_self hc, mul_comm]
    rw [eval_one_plus_three_sum_twelve, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hy.2.2 h x_minus_base) (hκ e he)

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
