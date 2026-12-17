module
public import Proofs.artin_hasse_witt_vectors

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open NumberField

private lemma product_formula_log_places {F : Type} [Field F] [NumberField F] {x : F}
    (hx : x ≠ 0) :
    ∑ᶠ w : FinitePlace F, Real.log (w x) =
      -∑ v : InfinitePlace F, v.mult * Real.log (v x) := by
  have hinf (v : InfinitePlace F) : 0 < v x := v.pos_iff.mpr hx
  have hfin (w : FinitePlace F) : 0 < w x := w.pos_iff.mpr hx
  have H_product_rule := prod_abs_eq_one hx
  have h := congrArg Real.log H_product_rule
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one H_product_rule) (right_ne_zero_of_mul_eq_one H_product_rule),
    Real.log_prod fun v _ ↦ (pow_pos (hinf v) _).ne', Real.log_finprod hfin, Real.log_one] at h
  simp only [Real.log_pow] at h
  linarith

theorem number_field_log_identity_polynomial_filtration_monotone_multiplicative_group_3 : number_field_log_identity_polynomial_filtration_monotone_multiplicative_group_2 := by
  intro F _ _ U q hU hq
  have hU₀ : (U : ℝ) ≠ 0 := (Nat.cast_pos.mpr hU).ne'
  have hq₀ : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have h_nonzero_conductor : ∑ v : InfinitePlace F, (v.mult : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hinf : ∑ v : InfinitePlace F, v.mult * Real.log (v ((U : F) / q)) =
      Module.finrank ℚ F * (Real.log U - Real.log q) := by
    simp only [map_div₀, InfinitePlace.map_natCast, ← Finset.sum_mul, h_nonzero_conductor,
      Real.log_div hU₀ hq₀]
  have hfin : ∑ᶠ w : FinitePlace F, Real.log (w (1 / (U : F))) =
      Module.finrank ℚ F * Real.log U := by
    simp only [one_div, map_inv₀, Real.log_inv, finsum_neg_distrib,
      product_formula_log_places (Nat.cast_ne_zero.mpr hU.ne' : (U : F) ≠ 0),
      InfinitePlace.map_natCast, ← Finset.sum_mul, h_nonzero_conductor, neg_neg]
  rw [hinf, hfin]
  ring

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
