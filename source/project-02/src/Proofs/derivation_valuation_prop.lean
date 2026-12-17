import Proofs.valuation_order_transfer

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

theorem derivation_valuation_bound_consequence : derivation_valuation_bound_mordell_heights_and_laurent_derivatives_2 := by
  intro L _ D O s η h
  induction h using AddSubgroup.closure_induction with
  | mem m hm =>
    obtain ⟨a, ha, u, hu, hs, rfl⟩ := hm
    refine ⟨u, hs, ?_⟩
    have hav : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
    have huv : O.valuation u ≤ 1 := (O.valuation_le_one_iff u).2 hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have cons_le_sum_pairs : O.valuation u ≠ 0 := by simpa using hu0
      rw [smul_eq_mul, map_mul, map_div₀]
      calc O.valuation a * O.valuation (D     u) ≤ O.valuation (D u) :=
            mul_le_of_le_one_left' hav
        _ ≤ O.valuation (D u) / O.valuation   u := by
            rw [le_div_iff₀ (zero_lt_iff.2    cons_le_sum_pairs)]
            exact mul_le_of_le_one_right'     huv
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, hxu⟩ := hx
    obtain ⟨w, hw, hyw⟩ := hy
    rcases le_total (O.valuation (D u / u)) (O.valuation (D w / w)) with hle | hle
    · exact ⟨w, hw, (Valuation.map_add _ x y).trans (max_le (hxu.trans hle) hyw)⟩
    · exact ⟨u, hu, (Valuation.map_add _ x y).trans (max_le hxu (hyw.trans hle))⟩
  | neg x _ hx =>
    obtain ⟨u, hu, hxu⟩ := hx
    exact ⟨u, hu, by rwa [Valuation.map_neg]⟩

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
