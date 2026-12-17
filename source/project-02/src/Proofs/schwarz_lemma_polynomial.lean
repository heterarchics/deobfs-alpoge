import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

section section_start_16

variable {κ : Type} [Field κ]

theorem coprime_from_bezout {p q u v : κ[X]} {r : κ} (h : u * p + v * q = C r)
    (hr : r ≠ 0) : IsCoprime p q :=
  ⟨C r⁻¹ * u, C r⁻¹ * v, by
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ hr, C_1]⟩

theorem quadratic_coprimality_from_determinant (a b c d e g : κ)
    (h : (a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e) ≠ 0) :
    IsCoprime (C a * X ^ 2 + C b * X + C c) (C d * X ^ 2 + C e * X + C g) := by
  have key : (C (a * d * e - b * d ^ 2) * X + C (-a * d * g + a * e ^ 2 - b * d * e + c * d ^ 2))
      * (C a * X ^ 2 + C b * X + C c) + (C (-a ^ 2 * e + a * b * d) * X
        + C (a ^ 2 * g - a * b * e - a * c * d + b ^ 2 * d)) * (C d * X ^ 2 + C e * X + C g)
      = C ((a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e)) := by
    simp only [map_add, map_sub, map_mul, map_neg, map_pow]
    ring
  exact coprime_from_bezout key h

theorem quadratic_separable_from_nonzero_discriminant (a b c : κ) (h : b ^ 2 - 4 * a * c ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Separable := by
  have key : C (-4 * a) * (C a * X ^ 2 + C b * X + C c)
      + (C (2 * a) * X + C b) * derivative (C a * X ^ 2 + C b * X + C c)
      = C (b ^ 2 - 4 * a * c) := by
    rw [derivative_add, derivative_add, derivative_C_mul_X_sq, derivative_C_mul_X, derivative_C,
      add_zero]
    simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat]
    ring
  exact coprime_from_bezout key h

theorem polynomial_factored_form (t : κ) : combined_field_map t =
    (C 4 * X ^ 2 + C (-4) * X + C 3) * (C (t + 1) * X ^ 2 + C (2 - 2 * t) * X + C t) *
      (C (t + 1) * X ^ 2 + C (-4 * t) * X + C (3 * t)) := by
  simp only [combined_field_map, map_add, map_sub, map_mul, map_neg, map_ofNat, map_one]
  ring

theorem polynomial_expanded_form (t : κ) : combined_field_map t =
    C (4 * (t + 1) ^ 2) * X ^ 6 + C (-4 * (t + 1) * (7 * t - 1)) * X ^ 5
      + C (75 * t ^ 2 + 6 * t - 5) * X ^ 4 + C (-2 * (53 * t ^ 2 - 14 * t - 3)) * X ^ 3
      + C (4 * t * (22 * t - 9)) * X ^ 2 + C (-6 * t * (7 * t - 3)) * X + C (9 * t ^ 2) := by
  simp only [combined_field_map, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
  ring

theorem char_zero_nonzero_small_integers (reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0) : (2 : κ) ≠ 0 ∧ (3 : κ) ≠ 0 :=
  ⟨fun h => reduction_coordinate_height_dichotomy (by linear_combination 3 * h), fun h => reduction_coordinate_height_dichotomy (by linear_combination 2 * h)⟩

theorem poly_degree_two (t : κ) (reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0)
    (ht : t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0) : degree_preservation_with_transcendental 2 (combined_field_map t) := by
  obtain ⟨h2, h3⟩ := char_zero_nonzero_small_integers reduction_coordinate_height_dichotomy
  obtain ⟨⟨⟨height_of_finite_family_nonneg, height_eq_one_when_in_ring⟩, h_t_ge_13⟩, max_coefficient_norm⟩ :
      ((t ≠ 0 ∧ t + 1 ≠ 0) ∧ 3 * t - 1 ≠ 0) ∧ t - 3 ≠ 0 := by
    simpa only [mul_ne_zero_iff] using ht
  have h4 : (4 : κ) ≠ 0 := by
    rw [show (4 : κ) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ h2
  have integral_valued_implies_bounded_denominator : (C 4 * X ^ 2 + C (-4) * X + C 3 : κ[X]) ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [leadingCoeff_quadratic h4]; exact h4)
  have norm_inv_two_rat_le_one : (C (t + 1) * X ^ 2 + C (2 - 2 * t) * X + C t : κ[X]) ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [leadingCoeff_quadratic height_eq_one_when_in_ring]; exact height_eq_one_when_in_ring)
  have hq3 : (C (t + 1) * X ^ 2 + C (-4 * t) * X + C (3 * t) : κ[X]) ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [leadingCoeff_quadratic height_eq_one_when_in_ring]; exact height_eq_one_when_in_ring)
  refine ⟨h2, ?_, ?_, ?_⟩
  · rw [polynomial_factored_form]
    refine ((quadratic_separable_from_nonzero_discriminant _ _ _ ?_).mul
      (quadratic_separable_from_nonzero_discriminant _ _ _ ?_)
      (quadratic_coprimality_from_determinant _ _ _ _ _ _ ?_)).mul
      (quadratic_separable_from_nonzero_discriminant _ _ _ ?_)
      ((quadratic_coprimality_from_determinant _ _ _ _ _ _ ?_).mul_left
        (quadratic_coprimality_from_determinant _ _ _ _ _ _ ?_))
    · exact fun h => pow_ne_zero 5 h2 (by linear_combination -h)
    · exact fun h => mul_ne_zero (pow_ne_zero 2 h2) h_t_ge_13 (by linear_combination -h)
    · exact fun h => mul_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 2 max_coefficient_norm) (by linear_combination h)
    · exact fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) height_of_finite_family_nonneg) max_coefficient_norm (by linear_combination h)
    · exact fun h => mul_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 2 h_t_ge_13) (by linear_combination h)
    · exact fun h => mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) h3) height_of_finite_family_nonneg)
        (pow_ne_zero 2 height_eq_one_when_in_ring) (by linear_combination h)
  · rw [polynomial_factored_form, natDegree_mul (mul_ne_zero integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one) hq3,
      natDegree_mul integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one, natDegree_quadratic h4, natDegree_quadratic height_eq_one_when_in_ring,
      natDegree_quadratic height_eq_one_when_in_ring]
  · rw [polynomial_factored_form, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_quadratic h4,
      leadingCoeff_quadratic height_eq_one_when_in_ring, leadingCoeff_quadratic height_eq_one_when_in_ring]
    exact ⟨2 * (t + 1), by ring⟩

theorem poly_explicit_derivatives (t x : κ) :
    (combined_field_map t).eval x =
      4 * t^2 * x^6 - 28 * t^2 * x^5 + 75 * t^2 * x^4 - 106 * t^2 * x^3 + 88 * t^2 * x^2
        - 42 * t^2 * x + 9 * t^2 + 8 * t * x^6 - 24 * t * x^5 + 6 * t * x^4 + 28 * t * x^3
        - 36 * t * x^2 + 18 * t * x + 4 * x^6 + 4 * x^5 - 5 * x^4 + 6 * x^3 ∧
    (derivative (combined_field_map t)).eval x =
      24 * t^2 * x^5 - 140 * t^2 * x^4 + 300 * t^2 * x^3 - 318 * t^2 * x^2 + 176 * t^2 * x
        - 42 * t^2 + 48 * t * x^5 - 120 * t * x^4 + 24 * t * x^3 + 84 * t * x^2 - 72 * t * x
        + 18 * t + 24 * x^5 + 20 * x^4 - 20 * x^3 + 18 * x^2 ∧
    (derivative (derivative (combined_field_map t))).eval x =
      120 * t^2 * x^4 - 560 * t^2 * x^3 + 900 * t^2 * x^2 - 636 * t^2 * x + 176 * t^2
        + 240 * t * x^4 - 480 * t * x^3 + 72 * t * x^2 + 168 * t * x - 72 * t + 120 * x^4
        + 80 * x^3 - 60 * x^2 + 36 * x := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [polynomial_expanded_form, derivative_add, derivative_C_mul_X_pow,
      derivative_C_mul_X, derivative_C, eval_add, eval_mul, eval_C, eval_pow, eval_X, add_zero,
      Nat.cast_ofNat] <;> norm_num <;> ring

theorem poly_vanishing_implies_zero (t x : κ) (reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0)
    (h : ∀ i ≤ 2, (derivative^[i] (combined_field_map t)).eval x = 0) : t = 0 ∧ x = 0 := by
  obtain ⟨h2, h3⟩ := char_zero_nonzero_small_integers reduction_coordinate_height_dichotomy
  obtain ⟨e0, e1, e2⟩ := poly_explicit_derivatives t x
  have pair_zero_eq_encode_decode_state : (combined_field_map t).eval x = 0 := h 0 (by norm_num)
  have f1 : (derivative (combined_field_map t)).eval x = 0 := h 1 (by norm_num)
  have f2 : (derivative (derivative (combined_field_map t))).eval x = 0 := h 2 (by norm_num)
  rw [e0] at pair_zero_eq_encode_decode_state
  rw [e1] at f1
  rw [e2] at f2
  have ht : (2 ^ 15 * 3 ^ 10 : κ) * t = 0 := by
    linear_combination
      (856341072 * t^4 * x^3 - 3247102188 * t^4 * x^2 + 3482480952 * t^4 * x - 109244106 * t^4
        - 16910481792 * t^3 * x^4 + 84791454496 * t^3 * x^3 - 136033934208 * t^3 * x^2
        + 80487811416 * t^3 * x - 21372796108 * t^3 - 30387849216 * t^2 * x^4
        + 47982308736 * t^2 * x^3 + 46538700424 * t^2 * x^2 - 49899388936 * t^2 * x
        + 20822572920 * t^2 - 10044253056 * t * x^4 - 29011224352 * t * x^3
        - 10162578720 * t * x^2 + 6370348104 * t * x - 8477592084 * t + 3433114368 * x^4
        + 6941580336 * x^3 + 1774735812 * x^2 + 227849328 * x + 1940626674) * pair_zero_eq_encode_decode_state
      + (-142723512 * t^4 * x^4 + 707694462 * t^4 * x^3 - 1132503633 * t^4 * x^2
        + 197589564 * t^4 * x + 369943119 * t^4 + 2818413632 * t^3 * x^5 - 17420058320 * t^3 * x^4
        + 37403466264 * t^3 * x^3 - 37176363548 * t^3 * x^2 + 23989318064 * t^3 * x
        - 8189043495 * t^3 + 5064641536 * t^2 * x^5 - 10147915072 * t^2 * x^4
        - 9871467628 * t^2 * x^3 + 19982370130 * t^2 * x^2 - 21679680480 * t^2 * x
        + 10452176613 * t^2 + 1674042176 * t * x^5 + 5877125392 * t * x^4 + 1077742296 * t * x^3
        - 1361474892 * t * x^2 + 4923724320 * t * x - 2813340357 * t - 572185728 * x^5
        - 1252294344 * x^4 - 170730018 * x^3 - 218044521 * x^2 - 678710988 * x + 107495424) * f1
      + (93868227 * t^4 * x^2 - 187736454 * t^4 * x + 93868227 * t^4 - 936105444 * t^3 * x^2
        + 1563192702 * t^3 * x - 860710941 * t^3 + 2127064194 * t^2 * x^2 - 3361127058 * t^2 * x
        + 1914885549 * t^2 - 475960644 * t * x^2 + 1084650858 * t * x - 523462419 * t
        - 13942125 * x^2 - 53747712 * x) * f2
  have height_of_finite_family_nonneg : t = 0 :=
    (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))
  subst height_of_finite_family_nonneg
  have hx : (2 ^ 2 * 3 ^ 8 : κ) * x = 0 := by
    linear_combination (-35760 * x^2 - 58720 * x + 6840) * pair_zero_eq_encode_decode_state
      + (5960 * x^3 + 10780 * x^2 - 2820 * x + 2430) * f1 + 729 * f2
  exact ⟨rfl, (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))⟩

theorem poly_reflected_nonzero_derivative (t : κ) (reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0) :
    ∃ i ≤ 2, (derivative^[i] (reflect 6 (combined_field_map t))).eval 0 ≠ 0 := by
  obtain ⟨h2, -⟩ := char_zero_nonzero_small_integers reduction_coordinate_height_dichotomy
  have key : ∀ i ≤ 6, (derivative^[i] (reflect 6 (combined_field_map t))).eval 0 =
      (i.factorial : κ) * (combined_field_map t).coeff (6 - i) := by
    intro i hi
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      coeff_reflect, revAt_le hi, nsmul_eq_mul]
  have main_result_280 : (combined_field_map t).coeff 6 = 4 * (t + 1) ^ 2 := by
    rw [polynomial_expanded_form]
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have four_element_fin_vector : (combined_field_map t).coeff 4 = 75 * t ^ 2 + 6 * t - 5 := by
    rw [polynomial_expanded_form]
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  by_cases h1 : t + 1 = 0
  · refine ⟨2, le_refl _, ?_⟩
    rw [key 2 (by norm_num)]
    show ((Nat.factorial 2 : ℕ) : κ) * (combined_field_map t).coeff 4 ≠ 0
    rw [four_element_fin_vector, show t = -1 by linear_combination h1,
      show ((Nat.factorial 2 : ℕ) : κ) * (75 * (-1) ^ 2 + 6 * -1 - 5) = 2 ^ 7 by
        norm_num [Nat.factorial]]
    exact pow_ne_zero _ h2
  · refine ⟨0, by norm_num, ?_⟩
    rw [key 0 (by norm_num)]
    show ((Nat.factorial 0 : ℕ) : κ) * (combined_field_map t).coeff 6 ≠ 0
    rw [main_result_280, Nat.factorial_zero, Nat.cast_one, one_mul, show (4 : κ) = 2 ^ 2 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h1)

end section_start_16

theorem genus_two_schwarz_lemma_property_instance : specific_polynomial_genus_two_property := by
  intro κ _ t reduction_coordinate_height_dichotomy
  exact ⟨poly_degree_two t reduction_coordinate_height_dichotomy, fun x hx => poly_vanishing_implies_zero t x reduction_coordinate_height_dichotomy hx,
    poly_reflected_nonzero_derivative t reduction_coordinate_height_dichotomy⟩

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
