import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace main_theorem_17

variable {κ : Type} [Field κ]

lemma poly_map_explicit_form : specific_quartic_polynomial.map (Int.castRingHom κ) =
    25 * X ^ 4 + 127 * X ^ 3 + 240 * X ^ 2 + 200 * X + 62 := by
  simp [specific_quartic_polynomial]

lemma poly_derivative_explicit_form : derivative (specific_quartic_polynomial.map (Int.castRingHom κ)) =
    100 * X ^ 3 + 381 * X ^ 2 + 480 * X + 200 := by
  rw [poly_map_explicit_form]
  simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_ofNat, derivative_X,
    Nat.cast_ofNat, C_ofNat]
  ring

lemma poly_coprime_with_derivative (reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0) : IsCoprime (specific_quartic_polynomial.map (Int.castRingHom κ))
    (derivative (specific_quartic_polynomial.map (Int.castRingHom κ))) := by
  have h : C (6 : κ)⁻¹ * (6 : κ[X]) = 1 := by
    rw [← C_ofNat, ← C_mul, inv_mul_cancel₀ reduction_coordinate_height_dichotomy, C_1]
  refine ⟨C (6 : κ)⁻¹ * (10000 * X ^ 2 + 25400 * X + 15613),
    C (6 : κ)⁻¹ * (-2500 * X ^ 3 - 9525 * X ^ 2 - 11871 * X - 4840), ?_⟩
  rw [poly_derivative_explicit_form, poly_map_explicit_form]
  linear_combination h

lemma nonzero_factor_of_product {a b c : κ} (h : c ≠ 0) (e : c = a * b) : a ≠ 0 := by
  rintro rfl
  exact h (by rw [e, zero_mul])

lemma valuation_bound_composition (r : ℕ) (hr : 0 < r) (h : (930 : κ) * r ≠ 0) :
    degree_preservation_with_transcendental (2 * r - 1) ((specific_quartic_polynomial.map (Int.castRingHom κ)).comp (X ^ r)) := by
  have h_ne_zero_6 : (930 : κ) ≠ 0 := left_ne_zero_of_mul h
  have hr' : (r : κ) ≠ 0 := right_ne_zero_of_mul h
  have h2 : (2 : κ) ≠ 0 := nonzero_factor_of_product (b := 465) h_ne_zero_6 (by norm_num)
  have h3 : (3 : κ) ≠ 0 := nonzero_factor_of_product (b := 310) h_ne_zero_6 (by norm_num)
  have h5 : (5 : κ) ≠ 0 := nonzero_factor_of_product (b := 186) h_ne_zero_6 (by norm_num)
  have h31 : (31 : κ) ≠ 0 := nonzero_factor_of_product (b := 30) h_ne_zero_6 (by norm_num)
  have reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0 := by
    rw [show (6 : κ) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have h_lambda_shrink : (62 : κ) ≠ 0 := by
    rw [show (62 : κ) = 2 * 31 by norm_num]; exact mul_ne_zero h2 h31
  have linear_bound_sq : (25 : κ) ≠ 0 := by
    rw [show (25 : κ) = 5 * 5 by norm_num]; exact mul_ne_zero h5 h5
  have total_coeff_degree : (specific_quartic_polynomial.map (Int.castRingHom κ)).natDegree = 4 := by
    rw [poly_map_explicit_form]; compute_degree!
  have hlead : (specific_quartic_polynomial.map (Int.castRingHom κ)).leadingCoeff = 25 := by
    rw [leadingCoeff, total_coeff_degree, poly_map_explicit_form]
    simp [coeff_X_pow, coeff_X]
  refine ⟨h2, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := poly_coprime_with_derivative reduction_coordinate_height_dichotomy
    rw [Separable, derivative_comp, derivative_X_pow]
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
    · exact ⟨0, C (r : κ)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hr', C_1]⟩
    · refine IsCoprime.pow_right (IsCoprime.symm ?_)
      refine (irreducible_X.coprime_iff_not_dvd).mpr ?_
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow hr.ne',
        poly_map_explicit_form]
      simpa using h_lambda_shrink
    · exact ⟨a.comp (X ^ r), b.comp (X ^ r), by
        rw [← mul_comp, ← mul_comp, ← add_comp, hab, one_comp]⟩
  · rw [natDegree_comp, total_coeff_degree, natDegree_X_pow]; omega
  · rw [leadingCoeff_comp (by rw [natDegree_X_pow]; omega), hlead, leadingCoeff_X_pow, one_pow,
      mul_one]
    exact ⟨5, by norm_num⟩

end main_theorem_17

theorem main_theorem_17 : ratio_set_condition := by
  refine ⟨fun κ _ h => ?_, fun r hr κ _ h => ?_⟩
  · have reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0 := by exact_mod_cast h
    have h2 : (2 : κ) ≠ 0 := main_theorem_17.nonzero_factor_of_product (b := 3) reduction_coordinate_height_dichotomy (by norm_num)
    have hm : (X ^ 6 - 2 : ℤ[X]).map  (Int.castRingHom κ) = X ^ 6 - C 2 := by
      rw [C_ofNat]; simp
    refine ⟨h2, ?_, ?_, ?_⟩
    · rw [hm]; exact separable_X_pow_sub_C 2 (by exact_mod_cast reduction_coordinate_height_dichotomy) h2
    · rw [hm]; compute_degree!
    · rw [hm, leadingCoeff_X_pow_sub_C (by norm_num)]; exact ⟨1, by ring⟩
  · rw [Polynomial.map_comp, Polynomial.map_pow, map_X]
    exact main_theorem_17.valuation_bound_composition r hr (by exact_mod_cast h)

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
