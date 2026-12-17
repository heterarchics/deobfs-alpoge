import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace product_formula_finite_support

variable {F : Type} [Field F] [NumberField F]

lemma product_formula_logs_product_formula_finite_support {x : F} (hx : x ≠ 0) :
    ∑ᶠ v : FinitePlace F, Real.log (v x) =
      -∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w x) := by
  have h := NumberField.prod_abs_eq_one hx
  have h2 : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.mpr hx
  have hl := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
    Real.log_one, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr hx) _).ne')] at hl
  simp only [Real.log_pow] at hl
  rw [← Real.log_finprod h2]
  linarith

lemma finite_places_nonunit_finite_number_field_product_formula {x : F} (hx : x ≠ 0) : {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

lemma valuations_above_finite (a : F) : {v : FinitePlace F | 1 < v a}.Finite := by
  by_cases ha : a = 0
  · refine Set.finite_empty.subset fun v (frame_derivative_formula : 1 < v a) => ?_
    rw [ha, map_zero] at frame_derivative_formula
    exact absurd frame_derivative_formula (by norm_num)
  · exact (finite_places_nonunit_finite_number_field_product_formula ha).subset fun v frame_derivative_formula => ne_of_gt frame_derivative_formula

lemma log_valuation_of_modified_element {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) (v : FinitePlace F) :
    Real.log (v ((R : F) * (if v a < 1 then 1 else a ^ e) / b)) =
      Real.log (v (R : F)) + e * log⁺ (v a) - Real.log (v b) := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have eval_eq_value : v (R : F) ≠ 0 := (FinitePlace.pos_iff.mpr hR').ne'
  have hvb : v b ≠ 0 := (FinitePlace.pos_iff.mpr hb).ne'
  split_ifs with h
  · rw [mul_one, map_div₀, Real.log_div eval_eq_value hvb,
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h.le)]
    ring
  · rw [not_lt] at h
    have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      norm_num at h
    have hva : v a ≠ 0 := (FinitePlace.pos_iff.mpr ha).ne'
    rw [map_div₀, map_mul, map_pow, Real.log_div (mul_ne_zero eval_eq_value (pow_ne_zero _ hva)) hvb,
      Real.log_mul eval_eq_value (pow_ne_zero _ hva), Real.log_pow,
      Real.posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h)]

lemma finite_2 {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) :
    {v : FinitePlace F | v ((R : F) * (if v a < 1 then 1 else a ^ e) / b) ≠ 1}.Finite := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  refine (((finite_places_nonunit_finite_number_field_product_formula hR').union (finite_places_nonunit_finite_number_field_product_formula hb)).union (valuations_above_finite a)).subset ?_
  intro v frame_derivative_formula
  simp only [Set.mem_ofPred_eq] at frame_derivative_formula
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn
  apply frame_derivative_formula
  split_ifs with h
  · rw [mul_one, map_div₀, h1, h2, div_one]
  · have : v a = 1 := le_antisymm h3 (not_lt.mp h)
    rw [map_div₀, map_mul, map_pow, h1, h2, this]
    simp

end product_formula_finite_support

theorem height_formula_with_correction_mordell_heights_and_laurent_derivatives_3 : product_formula_finite_support := by
  intro F _ _ a b e R c hb hR hc
  obtain rfl : c = fun v => (R : F) * (if v a < 1 then 1 else a ^ e) / b := funext hc
  refine ⟨product_formula_finite_support.finite_2 hb hR, ?_⟩
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have norm_at_infty : (Function.support fun v : FinitePlace F => Real.log (v (R : F))).Finite :=
    (product_formula_finite_support.finite_places_nonunit_finite_number_field_product_formula hR').subset fun v frame_derivative_formula h1 => frame_derivative_formula (by simp [h1])
  have filter_bilinear_form_step : (Function.support fun v : FinitePlace F => Real.log (v b)).Finite :=
    (product_formula_finite_support.finite_places_nonunit_finite_number_field_product_formula hb).subset fun v frame_derivative_formula h1 => frame_derivative_formula (by simp [h1])
  have sc_from_ack_two : (Function.support fun v : FinitePlace F => (e : ℝ) * log⁺ (v a)).Finite := by
    refine (product_formula_finite_support.valuations_above_finite a).subset fun v frame_derivative_formula => ?_
    simp only [Function.mem_support] at frame_derivative_formula
    by_contra h
    apply frame_derivative_formula
    rw [(Real.posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg v a)]; exact not_lt.mp h), mul_zero]
  simp_rw [product_formula_finite_support.log_valuation_of_modified_element hb hR]
  rw [finsum_sub_distrib (norm_at_infty.union sc_from_ack_two |>.subset (Function.support_add _ _)) filter_bilinear_form_step,
    finsum_add_distrib norm_at_infty sc_from_ack_two, ← mul_finsum, product_formula_finite_support.product_formula_logs_product_formula_finite_support hR', product_formula_finite_support.product_formula_logs_product_formula_finite_support hb,
    NumberField.logHeight₁_eq]
  have hRs : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R : F)) =
      Module.finrank ℚ F * Real.log R := by
    simp only [InfinitePlace.map_natCast]
    rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w b) - e * log⁺ (w a)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w b) -
        e * ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hRs, hS]
  ring

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
