module
public import Proofs.cross_derivative_poly
public import Proofs.frobenius_lift_witt
public import Proofs.partial_derivative_polynomials

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open Polynomial witt_vector_length_two
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (witt_vector_length_two p k) A] [CharP K p] {M : perfect_ring_data p k K A} {x y : A} {G : (witt_vector_length_two p k)[X][Y]}

theorem derivative_lift_identity (hG : aevalAeval x y G = 0) {φ : M.Lift} (hφ : φ.digit_value x = 0)
    (Q : (witt_vector_length_two p k)[X][Y]) :
    aevalAeval (M.red x) (M.red y) (derivative (restrict_witt_vector_polynomial G)) ^ p * φ.digit_value (aevalAeval x y Q) =
      aevalAeval (M.red x) (M.red y) (cross_derivative_wronskian G Q) := by
  have hx : φ.hom x = trunc_mk_coeff1 (M.red x) := by
    rw [teichmuller_rep_of_vanishing hφ, φ.witt_coeff_eq_red]
  have key : ∀ P : (witt_vector_length_two p k)[X][Y], φ.digit_value (aevalAeval x y P) =
      aevalAeval (M.red x) (M.red y) (flatten_bivariate_poly P) +
        aevalAeval (M.red x) (M.red y) (derivative (restrict_witt_vector_polynomial P)) ^ p * φ.digit_value y := by
    intro P
    rw [frobenius_lift_linear_recurrence_and_polynomial_bounds.digit_value, φ.lift_commutes_with_polynomial_eval, hx, eval_eval_char_p_decomposition, φ.witt_coeff_eq_red]
    rfl
  have h0 := key G
  rw [hG, frobenius_lift_linear_recurrence_and_polynomial_bounds.digit_value, map_zero, ghostComponent1_zero] at h0
  rw [key Q, cross_derivative_wronskian, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination -(aevalAeval (M.red x) (M.red y) (derivative (restrict_witt_vector_polynomial Q))) ^ p * h0

theorem quotient_lift_identity {d : Derivation k K K} (hd : d M.lift_to_extended_index = 1) (hx : d (M.red x) ≠ 0)
    (hG : aevalAeval x y G = 0)
    {x' : A} {num den : (witt_vector_length_two p k)[X][Y]} (h : x' * aevalAeval x y den = aevalAeval x y num) {ψ : M.Lift}
    (hψ : ψ.digit_value x' = 0) :
    ψ.digit_value x * aevalAeval (M.red x) (M.red y) (ternary_op (restrict_witt_vector_polynomial G) (restrict_witt_vector_polynomial den) (restrict_witt_vector_polynomial num)) ^ p =
      -aevalAeval (M.red x) (M.red y) (quotient_cross_derivative G num den) := by
  obtain ⟨φ, hφ⟩ := M.exists_lift_vanishing_at_u hx
  have h_extra_79 : aevalAeval (M.red x) (M.red y) (restrict_witt_vector_polynomial G) = 0 := by
    rw [← M.red_commutes_with_two_var_poly_eval, hG, map_zero]
  have e1 := derivative_lift_identity hG hφ num
  have e2 := derivative_lift_identity hG hφ den
  have eval_one_neg_three_sum_twelve := φ.lift_coordinate_mul x' (aevalAeval x y den)
  rw [h, M.red_commutes_with_two_var_poly_eval] at eval_one_neg_three_sum_twelve
  have eval_one_plus_three_sum_twelve : M.red x' * aevalAeval (M.red x) (M.red y) (restrict_witt_vector_polynomial den) =
      aevalAeval (M.red x) (M.red y) (restrict_witt_vector_polynomial num) := by
    rw [← M.red_commutes_with_two_var_poly_eval, ← M.red_commutes_with_two_var_poly_eval, ← map_mul, h]
  have eval_zero_neg_poly_eq_t_minus_three_sq := M.lift_difference_formula hd φ ψ x
  have eval_zero_neg_poly_eq_three_t_minus_one_sq := M.lift_difference_formula hd φ ψ x'
  rw [hφ, sub_zero] at eval_zero_neg_poly_eq_t_minus_three_sq
  rw [hψ] at eval_zero_neg_poly_eq_three_t_minus_one_sq
  set g := aevalAeval (M.red x) (M.red y) (derivative (restrict_witt_vector_polynomial G))
  set is_clearable_by_scaling := aevalAeval (M.red x) (M.red y) (restrict_witt_vector_polynomial den)
  set is_norm_on_R2 := aevalAeval (M.red x) (M.red y) (restrict_witt_vector_polynomial num)
  set ξ := M.red x'
  have hl : d is_norm_on_R2 = ξ * d is_clearable_by_scaling + is_clearable_by_scaling * d ξ := by
    rw [← eval_one_plus_three_sum_twelve, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hn := wronskian_bivariate_evaluation_identity_under_vanishing d h_extra_79 (restrict_witt_vector_polynomial num)
  have hd' := wronskian_bivariate_evaluation_identity_under_vanishing d h_extra_79 (restrict_witt_vector_polynomial den)
  have h_weight_4 : aevalAeval (M.red x) (M.red y) (ternary_op (restrict_witt_vector_polynomial G) (restrict_witt_vector_polynomial den) (restrict_witt_vector_polynomial num)) *
      d (M.red x) = g * is_clearable_by_scaling ^ 2 * d ξ := by
    simp only [ternary_op, map_sub, map_mul]
    linear_combination is_clearable_by_scaling * hn - is_norm_on_R2 * hd' + g * is_clearable_by_scaling * hl + g * d is_clearable_by_scaling * eval_one_plus_three_sum_twelve
  have h_pow_congr_2 := congrArg (· ^ p) h_weight_4
  have h_pow_congr := congrArg (· ^ p) eval_one_plus_three_sum_twelve
  rw [quotient_cross_derivative, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination
    (aevalAeval (M.red x) (M.red y) (ternary_op (restrict_witt_vector_polynomial G) (restrict_witt_vector_polynomial den) (restrict_witt_vector_polynomial num))) ^ p * eval_zero_neg_poly_eq_t_minus_three_sq
      + (ψ.digit_value M.coord - φ.digit_value M.coord) * h_pow_congr_2 - g ^ p * is_clearable_by_scaling ^ p * is_clearable_by_scaling ^ p * eval_zero_neg_poly_eq_three_t_minus_one_sq - is_clearable_by_scaling ^ p * e1
      + is_norm_on_R2 ^ p * e2 + g ^ p * is_clearable_by_scaling ^ p * eval_one_neg_three_sum_twelve + g ^ p * φ.digit_value (aevalAeval x y den) * h_pow_congr

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
