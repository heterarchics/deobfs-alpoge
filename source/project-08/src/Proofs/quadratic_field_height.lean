module
public import Proofs.collinear_cospherical_decomposition_2
public import Proofs.height_galois_invariance

public section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open NumberField Height Module diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]


theorem ht_invariant_under_equiv_quadratic_field_height_bounds (τ : F ≃ₐ[ℚ] F) (x : F) : ht (τ x) = ht x := height_galois_invariance_theorem F τ x

theorem finrank_positive_quadratic_field_height_bounds : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos

theorem height_nonneg_height_reduction_main_theorem (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrank_positive_quadratic_field_height_bounds.le

theorem ht_inv_valuation_height_bounds_5 (x : F) : ht x⁻¹ = ht x := by simp only [ht, logHeight₁_inv]

theorem ht_neg_valuation_height_bounds_5 (x : F) : ht (-x) = ht x := by simp only [ht, logHeight₁_neg]

theorem ht_one_valuation_height_bounds_5 : ht (1 : F) = 0 := by simp [ht]

theorem ht_mul_le_valuation_height_bounds_5 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) finrank_positive_quadratic_field_height_bounds.le

theorem ht_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← ht_inv_valuation_height_bounds_5 y]
  exact ht_mul_le_valuation_height_bounds_5 x y⁻¹

theorem ht_add_le_valuation_height_bounds_5 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have h := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  have hd := finrank_positive_quadratic_field_height_bounds (F := F)
  rw [ht, ht, ht, ← add_div, div_add' _ _ _ hd.ne']
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem ht_sub_le (x y : F) : ht (x - y) ≤ ht x + ht y + Real.log 2 := by
  rw [sub_eq_add_neg, ← ht_neg_valuation_height_bounds_5 y]
  exact ht_add_le_valuation_height_bounds_5 x (-y)

theorem mulHeight_eq_exp_finrank_height (x : F) : mulHeight₁ x = Real.exp (finrank ℚ F * ht x) := by
  rw [ht, mul_div_cancel₀ _ finrank_positive_quadratic_field_height_bounds.ne', logHeight₁_eq_log_mulHeight₁,
    Real.exp_log (mulHeight₁_pos x)]

end valuation_height_bounds_4.quadratic_field_height_bounds
