import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.elliptic_curve_torsion_frame
import Proofs.elliptic_curve_x_coord_formulas

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace elliptic_torsion_conjecture.C.adic_approximation_ratios

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {product_finite_type : Type} [Field product_finite_type] [DecidableEq product_finite_type]

def C_expression (e w r : product_finite_type) : product_finite_type := (2 * (1 + e * r) * (r + 1) + 4 * w * r) / (1 - e * r) ^ 2

def sq_2 {l : product_finite_type} (T : (augmented_label l).toAffine.Point) (j : ℕ) : product_finite_type := witt_index_inr_inr_inr_inl T * (witt_index_inr_inr_inr_inl (j • T))⁻¹

theorem ultrafilter_map_kernel_char {l : product_finite_type} (T : (augmented_label l).toAffine.Point) : sq_2 T 0 = 0 := by
  simp [sq_2, x_coordinate_identities.x_coord_zero_point]

theorem C_ratio_one {l : product_finite_type} (T : (augmented_label l).toAffine.Point) (h : witt_index_inr_inr_inr_inl T ≠ 0) : sq_2 T 1 = 1 := by
  simp [sq_2, h]

theorem C_ratio_torsion {l : product_finite_type} (T : (augmented_label l).toAffine.Point) (j : ℕ) (h : j • T = 0) :
    sq_2 T j = 0 := by
  simp [sq_2, h, x_coordinate_identities.x_coord_zero_point]

theorem C_main_identity [CharZero product_finite_type] (l : product_finite_type) (hl : l ≠ 0) (l_ne_one : l ≠ 1) (S T : (augmented_label l).toAffine.Point)
    (hT : T ≠ 0) (h_prod_ne_zero : witt_index_inr_inr_inr_inl T ≠ 0) (hS : S ≠ 0 → witt_index_inr_inr_inr_inl S ≠ 0) (kernel_nonzero : witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T ≠ l) :
    (S + T ≠ 0 → witt_index_inr_inr_inr_inl (S + T) ≠ 0) ∧
      witt_index_inr_inr_inr_inl T * (witt_index_inr_inr_inr_inl (S + T))⁻¹ + witt_index_inr_inr_inr_inl T * (witt_index_inr_inr_inr_inl (S - T))⁻¹ =
        C_expression (l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2) (a_le_t_minus_invR_times_J_t_eq_one l * (witt_index_inr_inr_inr_inl T)⁻¹) (witt_index_inr_inr_inr_inl T * (witt_index_inr_inr_inr_inl S)⁻¹) := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [zero_add, zero_sub, x_coordinate_identities.x_coord_negation, x_coordinate_identities.x_coord_zero_point, inv_zero, mul_zero]
    refine ⟨fun _ => h_prod_ne_zero, ?_⟩
    rw [mul_inv_cancel₀ h_prod_ne_zero]
    unfold C_expression
    norm_num
  · have hxS := hS hS0
    obtain ⟨h1, -, hp⟩ := sum_difference_polynomial_factorization_torsion_valuation_bounds_3 product_finite_type l hl l_ne_one S T hS0 hT kernel_nonzero
    refine ⟨h1, ?_⟩
    have hne' : witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T - l ≠ 0 := sub_ne_zero.mpr kernel_nonzero
    have hc : (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T - l) ^ 2 ≠ 0 := pow_ne_zero 2 hne'
    have hsum : (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T - l) ^ 2 * ((witt_index_inr_inr_inr_inl (S + T))⁻¹ + (witt_index_inr_inr_inr_inl (S - T))⁻¹) =
        2 * (witt_index_inr_inr_inr_inl S + witt_index_inr_inr_inr_inl T) * (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T + l) + 4 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T := by
      have h := congrArg (fun p => Polynomial.coeff p 1) hp
      rw [x_coordinate_identities.product_upper_set] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_C] at h
      norm_num at h
      first | linear_combination h | linear_combination -h
    have hr : (witt_index_inr_inr_inr_inl (S + T))⁻¹ + (witt_index_inr_inr_inr_inl (S - T))⁻¹ =
        (2 * (witt_index_inr_inr_inr_inl S + witt_index_inr_inr_inr_inl T) * (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T + l) + 4 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T) /
          (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T - l) ^ 2 := by
      rw [eq_div_iff hc]; linear_combination hsum
    rw [← mul_add, hr]
    have key : 1 - l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2 * (witt_index_inr_inr_inr_inl T * (witt_index_inr_inr_inr_inl S)⁻¹) = (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T - l) / (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T) := by
      field_simp
      try ring
    unfold C_expression
    rw [key]
    field_simp
    try ring

end

end elliptic_torsion_conjecture.C.adic_approximation_ratios
