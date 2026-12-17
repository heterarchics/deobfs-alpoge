import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

theorem aeval_mem_subring_mordell_heights_and_laurent_derivatives {L : Type} [Field L] (S : Subring L) (p : ℤ[X]) (x : L)
    (hx : x ∈ S) : aeval x p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using S.add_mem hp hq
  | monomial n a _ =>
    simpa using S.mul_mem (intCast_mem S a) (S.pow_mem hx (n + 1))

theorem derivation_valuation_condition_holds : closed_point_data := by
  intro L _ D O G x y hx hy hG h2 ⟨i, hi, frame_derivative_formula⟩
  have h_contain : x ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have mem_hypothesis : y ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ p : ℤ[X], aeval x p ∈ Subfield.closure ({x, y} : Set L) := fun p =>
    aeval_mem_subring_mordell_heights_and_laurent_derivatives (Subfield.closure _).toSubring p x h_contain
  have hint : ∀ p : ℤ[X], O.valuation (aeval x p) ≤ 1 := fun p =>
    (O.valuation_le_one_iff _).2 (aeval_mem_subring_mordell_heights_and_laurent_derivatives O.toSubring p x hx)
  have hvy : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hy1 : O.valuation y ≤ 1 := by
    have : O.valuation y ^ 2 ≤ 1 := by rw [← map_pow, hG]; exact hint G
    exact (pow_le_one_iff two_ne_zero).1 this
  have h_d_eq_eval : 2 * y * D y = aeval x (derivative G) * D x := by
    have := congrArg D hG
    rw [Derivation.leibniz_pow, Derivation.map_aeval] at this
    simp only [smul_eq_mul, nsmul_eq_mul] at this
    norm_num at this
    linear_combination this
  by_cases rep_zero_witness : D x = 0
  · exact ⟨x, h_contain, by simp [rep_zero_witness]⟩
  by_cases hc : O.valuation y ≤ O.valuation (aeval x (derivative G))
  · refine ⟨y, mem_hypothesis, ?_⟩
    have h_pow_le_pow_9 : (2 : L) ≠ 0 := by
      intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
    have e1 : D y / y = aeval x (derivative G) * D x / (2 * (y * y)) := by
      rw [← h_d_eq_eval]; field_simp
    have e2 : 1 / y * D x = D x * y / (y * y) := by field_simp
    simp only [e1, e2, map_div₀, map_mul, h2, one_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left ?_ _
    rw [mul_comm (O.valuation (aeval x (derivative G)))]
    exact mul_le_mul_right hc _
  push Not at hc
  rcases i with _ | _ | _ | i
  · simp only [Function.iterate_zero, id] at frame_derivative_formula
    have h_w_sigma_eq_one : O.valuation y = 1 := by
      refine le_antisymm hy1 ?_
      by_contra hlt
      push Not at hlt
      have : O.valuation y ^ 2 < 1 := pow_lt_one' hlt two_ne_zero
      rw [← map_pow, hG, frame_derivative_formula] at this
      exact lt_irrefl 1 this
    refine ⟨x, h_contain, ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl; exact rep_zero_witness (map_zero D)
    have hvx : 0 < O.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
    rw [map_mul, one_div, map_inv₀, h_w_sigma_eq_one, inv_one, one_mul, map_div₀, le_div_iff₀ hvx]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at frame_derivative_formula
    exact absurd (hc.trans_le hy1) (by rw [frame_derivative_formula]; exact lt_irrefl 1)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at frame_derivative_formula
    have h_valuation_bound_4 : D (aeval x (derivative G)) = aeval x (derivative (derivative G)) * D x := by
      rw [Derivation.map_aeval, smul_eq_mul]
    have kernel_nonzero : aeval x (derivative (derivative G)) ≠ 0 := by
      intro h'; rw [h', map_zero] at frame_derivative_formula; exact zero_ne_one frame_derivative_formula
    have hg0 : aeval x (derivative G) ≠ 0 := by
      intro h; apply rep_zero_witness
      have : aeval x (derivative (derivative G)) * D x = 0 := by rw [← h_valuation_bound_4, h, map_zero]
      exact (mul_eq_zero.1 this).resolve_left kernel_nonzero
    have injective_power_product : 0 < O.valuation (aeval x (derivative G)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)
    refine ⟨aeval x (derivative G), nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _, ?_⟩
    simp only [h_valuation_bound_4, map_div₀, map_mul, frame_derivative_formula, one_mul, one_div, map_inv₀]
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_right ((inv_le_inv₀ (zero_lt_iff.2 hvy) injective_power_product).2 hc.le) _
  · omega

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
