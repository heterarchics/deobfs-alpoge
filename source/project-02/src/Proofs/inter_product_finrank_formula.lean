import Proofs.valuation_finset_chains

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

theorem inter_product_formula_for_finrank_and_b_values : intermediate_prop_b := by
  intro F K _ _ j V
  obtain ⟨A, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (j.comp V.subtype)
  refine ⟨A, fun a => ⟨fun ha => ?_, fun ha => h ⟨a, ha⟩⟩⟩
  by_contra hav
  have ha0 : a ≠ 0 := by rintro rfl; exact hav V.zero_mem
  have hinv : a⁻¹ ∈ V := (V.mem_or_inv_mem a).resolve_left hav
  have hu : IsUnit ((j.comp V.subtype).codRestrict A.toSubring h ⟨a⁻¹, hinv⟩) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨j a, ha⟩, Subtype.ext ?_⟩
    show j a⁻¹ * j a = 1
    rw [map_inv₀, inv_mul_cancel₀ ((map_ne_zero j).2 ha0)]
  obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp (hl.map_nonunit _ hu)
  have e1 : a⁻¹ * (u : F) = 1 := congrArg Subtype.val hu'
  have e2 : (u : F) = a := by
    have eval_one_neg_three_sum_twelve := congrArg (a * ·) e1
    rw [mul_inv_cancel_left₀ ha0, mul_one] at eval_one_neg_three_sum_twelve
    exact eval_one_neg_three_sum_twelve
  exact hav (e2 ▸ u.2)

end bounded_height_framework.scheme_height_bounds.Inter
