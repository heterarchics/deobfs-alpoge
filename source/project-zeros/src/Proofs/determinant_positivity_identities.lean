module
public import Proofs.sieve_weight_constructions

@[expose] public section

open Polynomial
open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.determinant_and_rescaling_identities

theorem aux_product_positive (v : Fin 3) : 0 < complement_weight v * A v := by
  fin_cases v <;> norm_num [complement_weight, A]

theorem la_pos (v : Fin 3) : 0 < la v := Real.sqrt_pos.2 (aux_product_positive v)

theorem la_squared_eq_times_A (v : Fin 3) : la v ^ 2 = complement_weight v * A v := Real.sq_sqrt (aux_product_positive v).le

theorem determinant_equals_four_over_125_determinant_log_sum : det = 4 / 125 := by norm_num [det, constant_fourteen_twentyfifths, constant_six_twentyfifths, c_coeff]

theorem det_pos_x : 0 < det := by rw [determinant_equals_four_over_125_determinant_log_sum]; norm_num

theorem sqrt_det_squared : Real.sqrt det ^ 2 = det := Real.sq_sqrt det_pos_x.le

theorem det_equals_product_A : det = ∏ v, A v := by
  rw [Fin.prod_univ_three, determinant_equals_four_over_125_determinant_log_sum]; norm_num [A]

theorem diag_equals_times_A {v : Fin 3} {t : ℤ} (h : Q_to_B v = some t) : cross_coefficient_bilinear_form t t = complement_weight v * A v := by
  fin_cases v <;> simp [Q_to_B] at h <;> subst h <;> norm_num [cross_coefficient_bilinear_form, complement_weight, A, constant_fourteen_twentyfifths, constant_six_twentyfifths, c_coeff]

theorem weight_sum_equals_aux_times_A : c_coeff = complement_weight 2 * A 2 := by norm_num [c_coeff, complement_weight, A]

theorem linear_poly_at_zero_decomposition : linear_poly_sieve_constructions 0 = C ((constant_fourteen_twentyfifths + constant_six_twentyfifths * (-1)) / la 0) + C ((constant_six_twentyfifths + c_coeff * (-1)) / la 0) * X := by
  simp [linear_poly_sieve_constructions, Q_to_B]

theorem one_eval_determinant_and_rescaling_identities_2 : linear_poly_sieve_constructions 1 = C ((constant_fourteen_twentyfifths + constant_six_twentyfifths * (-2)) / la 1) + C ((constant_six_twentyfifths + c_coeff * (-2)) / la 1) * X := by
  simp [linear_poly_sieve_constructions, Q_to_B]

theorem two_factorization : linear_poly_sieve_constructions 2 = C (constant_six_twentyfifths / la 2) + C (c_coeff / la 2) * X := by
  simp [linear_poly_sieve_constructions, Q_to_B]

theorem zero_eval_x : shifted_poly 0 = C (Real.sqrt det / la 0) * (X - C (-1)) := by
  simp [shifted_poly, Q_to_B]

theorem one_eval_determinant_and_rescaling_identities_3 : shifted_poly 1 = C (Real.sqrt det / la 1) * (X - C (-2)) := by
  simp [shifted_poly, Q_to_B]

theorem shifted_poly_at_two_equals_constant : shifted_poly 2 = C (Real.sqrt det / la 2) := by
  simp [shifted_poly, Q_to_B]

theorem b_rescaling_identity {ℓ s q d a b t σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d * ((σ - t) * (τ - t)) = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) =
      ((a + b * σ) * (a + b * τ) + s ^ 2 * ((σ - t) * (τ - t))) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem lattice_absorption_law {ℓ s q d a b σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) =
      ((a + b * σ) * (a + b * τ) + s ^ 2) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem bilinear_form_decomposition_sieve_constructions (v : Fin 3) (σ τ : ℝ) :
    cross_coefficient_bilinear_form σ τ = (linear_poly_sieve_constructions v).eval σ * (linear_poly_sieve_constructions v).eval τ + (shifted_poly v).eval σ * (shifted_poly v).eval τ := by
  fin_cases v
  · show cross_coefficient_bilinear_form σ τ = (linear_poly_sieve_constructions 0).eval σ * (linear_poly_sieve_constructions 0).eval τ + (shifted_poly 0).eval σ * (shifted_poly 0).eval τ
    rw [linear_poly_at_zero_decomposition, zero_eval_x]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine b_rescaling_identity (la_pos 0).ne' (la_squared_eq_times_A 0) sqrt_det_squared ?_
    rw [determinant_equals_four_over_125_determinant_log_sum]; norm_num [cross_coefficient_bilinear_form, complement_weight, A, constant_fourteen_twentyfifths, constant_six_twentyfifths, c_coeff]; ring
  · show cross_coefficient_bilinear_form σ τ = (linear_poly_sieve_constructions 1).eval σ * (linear_poly_sieve_constructions 1).eval τ + (shifted_poly 1).eval σ * (shifted_poly 1).eval τ
    rw [one_eval_determinant_and_rescaling_identities_2, one_eval_determinant_and_rescaling_identities_3]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine b_rescaling_identity (la_pos 1).ne' (la_squared_eq_times_A 1) sqrt_det_squared ?_
    rw [determinant_equals_four_over_125_determinant_log_sum]; norm_num [cross_coefficient_bilinear_form, complement_weight, A, constant_fourteen_twentyfifths, constant_six_twentyfifths, c_coeff]; ring
  · show cross_coefficient_bilinear_form σ τ = (linear_poly_sieve_constructions 2).eval σ * (linear_poly_sieve_constructions 2).eval τ + (shifted_poly 2).eval σ * (shifted_poly 2).eval τ
    rw [two_factorization, shifted_poly_at_two_equals_constant]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    refine lattice_absorption_law (la_pos 2).ne' (la_squared_eq_times_A 2) sqrt_det_squared ?_
    rw [determinant_equals_four_over_125_determinant_log_sum]; norm_num [cross_coefficient_bilinear_form, complement_weight, A, constant_fourteen_twentyfifths, constant_six_twentyfifths, c_coeff]; ring

theorem alpha_rescaling_identity {ℓ q α a b σ τ : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) :
    α * ((a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ)) = α / q * ((a + b * σ) * (a + b * τ)) := by
  rw [← hq]
  field_simp

theorem sum_eval_equals (σ τ : ℝ) : ∑ v, complement_weight v * ((linear_poly_sieve_constructions v).eval σ * (linear_poly_sieve_constructions v).eval τ) = cross_coefficient_bilinear_form σ τ := by
  rw [Fin.sum_univ_three, linear_poly_at_zero_decomposition, one_eval_determinant_and_rescaling_identities_2, two_factorization]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [alpha_rescaling_identity (la_pos 0).ne' (la_squared_eq_times_A 0), alpha_rescaling_identity (la_pos 1).ne' (la_squared_eq_times_A 1),
    alpha_rescaling_identity (la_pos 2).ne' (la_squared_eq_times_A 2)]
  norm_num [cross_coefficient_bilinear_form, complement_weight, A, constant_fourteen_twentyfifths, constant_six_twentyfifths, c_coeff]
  ring

end spectral_character_approximation.Filter.determinant_and_rescaling_identities
