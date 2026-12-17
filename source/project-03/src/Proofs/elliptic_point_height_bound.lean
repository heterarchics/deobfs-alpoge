module
public import Proofs.integral_point_height_bounds
public import Proofs.elliptic_curve_height_bound_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_3.matrix_filtration_data valuation_height_bounds_3.heights_valuations_kahler

private lemma log_height_quotient_bound_integral_point_heights {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    {n : ℕ} (v : ι → K) (g : Fin n → ι) (k : Fin n) :
    logHeight₁ ((∑ i, v (g i)) / v (g k)) ≤ totalWeight K * Real.log n + logHeight v := by
  rw [logHeight₁_div_eq_logHeight]
  let f : Fin 2 × Fin n → Fin 2 := fun p => if p.1 = 0 ∨ p.2 = k then 1 else 0
  let A : Fin 2 × Fin n → K := ![(0 : K), 1] ∘ f
  have hA : logHeight A ≤ 0 := by
    have h0 : logHeight ![(0 : K), 1] = 0 := by
      rw [logHeight_cons_zero]
      exact logHeight_eq_zero_of_subsingleton _
    simpa [h0] using logHeight_comp_le f ![(0 : K), 1]
  have height_bound_bilinear : ![∑ i, v (g i), v (g k)] = fun r => ∑ i, A (r, i) * (v ∘ g) i := by
    ext r
    fin_cases r
    · simp [A, f]
    · simp [A, f, apply_ite, Finset.sum_ite_eq']
  rw [height_bound_bilinear]
  refine (logHeight_linearMap_apply_le A (v ∘ g)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  linarith [logHeight_comp_le g v]

private def elliptic_curve_index_map : Fin 9 → Fin 7 := ![0, 1, 1, 2, 4, 4, 5, 5, 6]

private lemma log_height_bound_for_y4_ratio {F : Type} [Field F] [NumberField F] {a b x y : F}
    (hy : y ^ 2 = x ^ 3 + a * x + b) (j : Fin 7) (k : Fin 9) (hk : elliptic_curve_index_map k = j) :
    logHeight₁ (y ^ 4 / elliptic_curve_height_vector a b x j) ≤
      finrank ℚ F * Real.log 9 + logHeight (elliptic_curve_height_vector a b x) := by
  have hsum : y ^ 4 = ∑ i : Fin 9, elliptic_curve_height_vector a b x (elliptic_curve_index_map i) := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy]
    simp [Fin.sum_univ_succ, elliptic_curve_height_vector, elliptic_curve_index_map]
    ring
  have h_const_apply : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := log_height_quotient_bound_integral_point_heights (elliptic_curve_height_vector a b x) elliptic_curve_index_map k
  rw [h_const_apply, hk, ← hsum] at h
  exact_mod_cast h

theorem point_height_inequality_main_result : point_height_inequality := by
  intro F _ _ a b x y hy hΔ
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_const_apply : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · right
      rintro rfl
      exact hΔ (by simp [ha])
    · exact Or.inl ha
  have hw : (![x ^ 6, a ^ 3, b ^ 2] : Fin 3 → F) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h1 h2
    rcases hab with h | h <;> contradiction
  set H := logHeight ![x ^ 6, a ^ 3, b ^ 2] with hH
  set d : ℝ := (finrank ℚ F : ℝ) with d_finrank
  have hL := elliptic_height_vector_bound hw
  have h_alg_indep_apply : 0 ≤ H := logHeight_nonneg _
  have ha0 := zero_le_logHeight₁ a
  have corollary_Q := zero_le_logHeight₁ b
  have hx0 := zero_le_logHeight₁ x
  have hy0 := zero_le_logHeight₁ y
  have h_log_two_nonneg : d * Real.log 2 ≤ d := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    nlinarith
  have h_log_nine_le_eight : d * Real.log 9 ≤ 8 * d := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)
    nlinarith
  have pow_le_pow_2 : 6 * logHeight₁ x ≤ H + 3 * logHeight₁ a + 2 * logHeight₁ b := by
    have reduction_coordinate_height_dichotomy : logHeight₁ (x ^ 6) = 6 * logHeight₁ x := by rw [logHeight₁_pow]; norm_num
    have h3 : logHeight₁ (a ^ 3) = 3 * logHeight₁ a := by rw [logHeight₁_pow]; norm_num
    have h2 : logHeight₁ (b ^ 2) = 2 * logHeight₁ b := by rw [logHeight₁_pow]; norm_num
    rcases hab with ha | hb
    · have := logHeight1_element_bound (v := ![x ^ 6, a ^ 3, b ^ 2]) 0 (j := 1) (by simpa using ha)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linarith
    · have := logHeight1_element_bound (v := ![x ^ 6, a ^ 3, b ^ 2]) 0 (j := 2) (by simpa using hb)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
      linarith
  have hy2 : 2 * logHeight₁ y ≤ 2 * d * Real.log 2 + 4 * logHeight₁ x + logHeight₁ a + logHeight₁ b := by
    have h2 : logHeight₁ (y ^ 2) = 2 * logHeight₁ y := by rw [logHeight₁_pow]; norm_num
    have h3 : logHeight₁ (x ^ 3) = 3 * logHeight₁ x := by rw [logHeight₁_pow]; norm_num
    have e1 := logHeight₁_add_le (x ^ 3 + a * x) b
    have e2 := logHeight₁_add_le (x ^ 3) (a * x)
    have eval_rename_sum_inr_eq_aeval_map := logHeight₁_mul_le a x
    rw [← hy, h2, h_const_apply] at e1
    rw [h_const_apply, h3] at e2
    linarith
  have eta_in_interval : logHeight₁ ((x / y) ^ 4 * a) ≤ d * Real.log 9 + H := by
    have e : (x / y) ^ 4 * a = (y ^ 4 / elliptic_curve_height_vector a b x 1)⁻¹ := by
      simp only [elliptic_curve_height_vector]
      simp
      field_simp
    rw [e, logHeight₁_inv]
    have := log_height_bound_for_y4_ratio hy 1 1 rfl
    linarith
  have find_greatest_le_six : 2 * logHeight₁ ((x / y) ^ 6 * b) ≤ 3 * (d * Real.log 9 + H) := by
    have e : ((x / y) ^ 6 * b) ^ 2 = ((y ^ 4 / elliptic_curve_height_vector a b x 0) * (y ^ 4 / elliptic_curve_height_vector a b x 0) *
        (y ^ 4 / elliptic_curve_height_vector a b x 6))⁻¹ := by
      simp only [elliptic_curve_height_vector]
      simp
      field_simp
    have h2 : logHeight₁ (((x / y) ^ 6 * b) ^ 2) = 2 * logHeight₁ ((x / y) ^ 6 * b) := by
      rw [logHeight₁_pow]; norm_num
    rw [← h2, e, logHeight₁_inv]
    have m1 := logHeight₁_mul_le ((y ^ 4 / elliptic_curve_height_vector a b x 0) * (y ^ 4 / elliptic_curve_height_vector a b x 0))
      (y ^ 4 / elliptic_curve_height_vector a b x 6)
    have double_poly_map := logHeight₁_mul_le (y ^ 4 / elliptic_curve_height_vector a b x 0) (y ^ 4 / elliptic_curve_height_vector a b x 0)
    have drop_first_var_aeval := log_height_bound_for_y4_ratio hy 0 0 rfl
    have bounded_isotropic_set_cardinality := log_height_bound_for_y4_ratio hy 6 8 rfl
    linarith
  have hW : normalized_log_height_integral_point_heights a b x = H / (12 * d) := rfl
  simp only [ht, hW]
  constructor
  · rw [← add_div, show (100 : ℝ) * (1 + logHeight₁ a / d + logHeight₁ b / d + H / (12 * d)) =
      100 * (d + logHeight₁ a + logHeight₁ b + H / 12) / d by field_simp]
    gcongr
    linarith
  · rw [← add_div, show (100 : ℝ) * (1 + H / (12 * d)) = 100 * (d + H / 12) / d by field_simp]
    gcongr
    linarith

end valuation_height_bounds_3.Integral
