module
public import Proofs.integral_elliptic_polynomials

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module diophantine_approximation_height_bounds

section Helpers
variable {F : Type} [Field F] [NumberField F]

private theorem finrank_q_F_positive : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private theorem height_one_heights_valuations_kahler : ht (1 : F) = 0 := by rw [ht, logHeight₁_one, zero_div]

private theorem ht_add_le_log2_add (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_q_F_positive (F := F)
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log 2) (finrank ℚ F : ℝ)]

private theorem ht_mul_le_add_integral_point_heights (x y : F) : ht (x * y) ≤ ht x + ht y := by
  simp only [ht]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) finrank_q_F_positive.le

private theorem ht_div_le_add (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  refine (ht_mul_le_add_integral_point_heights x y⁻¹).trans ?_
  simp only [ht, logHeight₁_inv, le_refl]

private theorem ht_natCast_le (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, ht, logHeight₁_zero, zero_div, le_refl]
  | succ n ih =>
    have h := ht_add_le_log2_add (n : F) 1
    rw [height_one_heights_valuations_kahler] at h
    push_cast
    linarith

private theorem ht_pow_le_mul_integral_point_heights (x : F) (n : ℕ) :
    ht (x ^ n) ≤ n * ht x := by
  induction n with
  | zero => simp only [pow_zero, height_one_heights_valuations_kahler, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    rw [pow_succ]
    have h := ht_mul_le_add_integral_point_heights (x ^ n) x
    push_cast
    linarith

end Helpers

theorem height_sum_polynomial_bound {F : Type} [Field F] [NumberField F] (a b c x y : F) :
    ∑ j, ht (integral_discriminant_tuple a b c j) + ∑ l, ht (integral_x_coords a x y l) ≤
      5 * ht a + 3 * ht b + ht c + 4 * ht x + 2 * ht y + 50 := by
  simp only [Fin.sum_univ_five, Fintype.sum_sum_type, Fin.sum_univ_four, Finset.univ_unique,
    Finset.sum_singleton, integral_discriminant_tuple, integral_x_coords, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
  have reduction_coordinate_height_dichotomy : ht (6 : F) ≤ 6 * Real.log 2 := by exact_mod_cast ht_natCast_le (F := F) 6
  have h4 : ht (4 : F) ≤ 4 * Real.log 2 := by exact_mod_cast ht_natCast_le (F := F) 4
  have h_exp_lower_bound_2 : ht (27 : F) ≤ 27 * Real.log 2 := by exact_mod_cast ht_natCast_le (F := F) 27
  have h3 : ht (3 : F) ≤ 3 * Real.log 2 := by exact_mod_cast ht_natCast_le (F := F) 3
  have h2 : ht (2 : F) ≤ 2 * Real.log 2 := by exact_mod_cast ht_natCast_le (F := F) 2
  have analytic_equiv_property_implication := ht_pow_le_mul_integral_point_heights a 3
  have hb2 := ht_pow_le_mul_integral_point_heights b 2
  have hx2 := ht_pow_le_mul_integral_point_heights x 2
  have e1 := ht_add_le_log2_add (4 * a ^ 3) (27 * b ^ 2)
  have e2 := ht_mul_le_add_integral_point_heights (4 : F) (a ^ 3)
  have eval_rename_sum_inr_eq_aeval_map := ht_mul_le_add_integral_point_heights (27 : F) (b ^ 2)
  have f1 := ht_div_le_add (3 * x ^ 2 + a) 2
  have f2 := ht_add_le_log2_add (3 * x ^ 2) a
  have parametric_hypotheses_imply_cardinality_bound := ht_mul_le_add_integral_point_heights (3 : F) (x ^ 2)
  have g1 := ht_add_le_log2_add x 1
  have g2 := ht_add_le_log2_add y 1
  rw [height_one_heights_valuations_kahler] at g1 g2
  have hl := Real.log_two_lt_d9
  push_cast at analytic_equiv_property_implication hb2 hx2
  linarith

end valuation_height_bounds_3.Integral
