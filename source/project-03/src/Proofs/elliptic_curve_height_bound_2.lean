module
public import Proofs.elliptic_integral_points

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_3.heights_valuations_kahler

def elliptic_curve_height_vector {K : Type*} [Field K] (a b x : K) : Fin 7 → K :=
  ![x ^ 6, x ^ 4 * a, x ^ 2 * a ^ 2, a ^ 3, x ^ 3 * b, x * a * b, b ^ 2]

private lemma logHeight1_ratio_bound {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    (v : ι → K) (i j : ι) : logHeight₁ (v i / v j) ≤ logHeight v := by
  rw [logHeight₁_div_eq_logHeight]
  have h : ![v i, v j] = v ∘ ![i, j] := by
    ext k; fin_cases k <;> rfl
  rw [h]
  exact logHeight_comp_le _ _

lemma logHeight1_element_bound {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    {v : ι → K} (i : ι) {j : ι} (hj : v j ≠ 0) : logHeight₁ (v i) ≤ logHeight v + logHeight₁ (v j) := by
  have boolean_component_weight : v ≠ 0 := fun h => hj (by simp [h])
  have h2 : (![v j, 1] : Fin 2 → K) ≠ 0 := by
    intro h; simpa using congrFun h 1
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← logHeight_smul_eq_logHeight _ hj,
    ← logHeight_fun_mul_eq boolean_component_weight h2]
  have h : v j • ![v i, 1] = (fun p : ι × Fin 2 => v p.1 * ![v j, 1] p.2) ∘ ![(i, 0), (j, 1)] := by
    ext k; fin_cases k <;> simp [mul_comm]
  rw [h]
  exact logHeight_comp_le _ _

lemma elliptic_height_vector_bound {K : Type*} [Field K] [AdmissibleAbsValues K] {a b x : K}
    (hw : ![x ^ 6, a ^ 3, b ^ 2] ≠ 0) :
    logHeight (elliptic_curve_height_vector a b x) ≤ logHeight ![x ^ 6, a ^ 3, b ^ 2] := by
  let f : Fin 7 → Fin 6 → Fin 3 := ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1], ![0, 0, 0, 2, 2, 2], ![0, 1, 1, 2, 2, 2], ![2, 2, 2, 2, 2, 2]]
  let S : (Fin 6 → Fin 3) → K := fun I => ∏ k, (fun _ : Fin 6 => ![x ^ 6, a ^ 3, b ^ 2]) k (I k)
  have house_pow_le_pow_house : elliptic_curve_height_vector a b x ^ 6 = S ∘ f := by
    ext i; fin_cases i <;> simp [S, f, elliptic_curve_height_vector, Fin.prod_univ_succ] <;> ring
  have reduction_coordinate_height_dichotomy := logHeight_pow (elliptic_curve_height_vector a b x) 6
  rw [house_pow_le_pow_house] at reduction_coordinate_height_dichotomy
  have H_product_rule : logHeight S = ∑ _k : Fin 6, logHeight ![x ^ 6, a ^ 3, b ^ 2] :=
    logHeight_fun_prod_eq (x := fun _ : Fin 6 => ![x ^ 6, a ^ 3, b ^ 2]) fun _ => hw
  have hle := logHeight_comp_le f S
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H_product_rule
  push_cast at reduction_coordinate_height_dichotomy H_product_rule
  linarith

private lemma elliptic_ratio_height_bound {F : Type} [Field F] [NumberField F] {a b x y : F}
    (hy : y ^ 2 = x ^ 3 + a * x + b) (j : Fin 7) :
    logHeight₁ (y ^ 4 / elliptic_curve_height_vector a b x j) ≤
      finrank ℚ F * Real.log 9 + 9 * logHeight (elliptic_curve_height_vector a b x) := by
  have hsum : y ^ 4 = ∑ k : Fin 9, elliptic_curve_height_vector a b x (![0, 1, 1, 2, 4, 4, 5, 5, 6] k) := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy]
    simp [Fin.sum_univ_succ, elliptic_curve_height_vector]
    ring
  rw [hsum, Finset.sum_div]
  refine (logHeight₁_sum_le _ _).trans ?_
  have h_const_apply : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    logHeight1_ratio_bound (elliptic_curve_height_vector a b x) (![0, 1, 1, 2, 4, 4, 5, 5, 6] k) j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h_const_apply, Finset.card_univ, Fintype.card_fin]
  push_cast at h ⊢
  linarith

theorem elliptic_curve_height_bound_theorem : ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
    y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ht x + ht y ≤ C * (1 + ht a + ht b + normalized_log_height_integral_point_heights a b x) ∧
        ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ C * (1 + normalized_log_height_integral_point_heights a b x) := by
  refine ⟨300, by norm_num, fun F _ _ a b x y hy hΔ => ?_⟩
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
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_log_nine_le_eight : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)
    linarith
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
  have eta_in_interval : logHeight₁ ((x / y) ^ 4 * a) ≤ d * Real.log 9 + 9 * H := by
    have e : (x / y) ^ 4 * a = (y ^ 4 / elliptic_curve_height_vector a b x 1)⁻¹ := by
      simp only [elliptic_curve_height_vector]
      simp
      field_simp
    rw [e, logHeight₁_inv]
    have := elliptic_ratio_height_bound hy 1
    linarith
  have find_greatest_le_six : 2 * logHeight₁ ((x / y) ^ 6 * b) ≤ 3 * (d * Real.log 9 + 9 * H) := by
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
    have drop_first_var_aeval := elliptic_ratio_height_bound hy 0
    have bounded_isotropic_set_cardinality := elliptic_ratio_height_bound hy 6
    linarith
  have hy0 := zero_le_logHeight₁ y
  have hW : normalized_log_height_integral_point_heights a b x = H / (12 * d) := rfl
  simp only [ht, hW]
  constructor
  · rw [← add_div, show (300 : ℝ) * (1 + logHeight₁ a / d + logHeight₁ b / d + H / (12 * d)) =
      300 * (d + logHeight₁ a + logHeight₁ b + H / 12) / d by field_simp]
    gcongr
    nlinarith
  · rw [← add_div, show (300 : ℝ) * (1 + H / (12 * d)) = 300 * (d + H / 12) / d by field_simp]
    gcongr
    nlinarith

end valuation_height_bounds_3.Integral
