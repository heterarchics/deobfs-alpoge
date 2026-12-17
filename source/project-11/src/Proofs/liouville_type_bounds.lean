import Proofs.poly_homogenization_bounds

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 MvPolynomial

theorem liouville_type_inequality {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    |((eval_two_var (homogenization_diophantine_bounds.homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d * |α - x / y|) := by
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : eval_two_var (homogenization_diophantine_bounds.homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y ≠ 0 :=
      homogenization_diophantine_bounds.homogenize_nonvanishing hfd hd hirr x y hy.ne'
  have complexification_tensor_lift : 1 ≤ complexification_and_tensor_lift f := by
    rw [← homogenization_diophantine_bounds.homogenize_natDegree d f]
    apply homogenization_diophantine_bounds.full_reduction_construction_lower_bound
    intro h
    apply hF0
    rw [h]
    simp [eval_two_var]
  have h_eval_zero : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have top_val_lt_top : |α| ≤ complexification_and_tensor_lift f := homogenization_diophantine_bounds.root_bound_by_leading_coefficient hfd (by omega) rational_in_zmultiples_implies_zero complexification_tensor_lift h_eval_zero
  have hrR : |(x : ℝ) / y| ≤ complexification_and_tensor_lift f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := homogenization_diophantine_bounds.poly_eval_lipschitz_bound hfd
      (by linarith : (1 : ℝ) ≤ complexification_and_tensor_lift f + 1) hrR (by linarith : |α| ≤ complexification_and_tensor_lift f
      + 1)
  rw [h_eval_zero, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have boolean_component_weight := homogenization_diophantine_bounds.homogenization_eval_identity_homogenization_diophantine_bounds (K := ℝ) hfd.le x y hY.ne'
  rw [boolean_component_weight, abs_mul, abs_pow, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)

theorem liouville_lower_bound {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    1 / ((d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d * (y : ℝ) ^ d) ≤ |α - x / y| := by
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : eval_two_var (homogenization_diophantine_bounds.homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y ≠ 0 :=
      homogenization_diophantine_bounds.homogenize_nonvanishing hfd hd hirr x y hy.ne'
  have complexification_tensor_lift : 1 ≤ complexification_and_tensor_lift f := by
    rw [← homogenization_diophantine_bounds.homogenize_natDegree d f]
    apply homogenization_diophantine_bounds.full_reduction_construction_lower_bound
    intro h
    apply hF0
    rw [h]
    simp [eval_two_var]
  have finrank_pos_2 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have abs_norm_pos_2 : 0 < (d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d * (y : ℝ) ^ d := by
    have : (0 : ℝ) < complexification_and_tensor_lift f + 1 := by linarith
    have : (0 : ℝ) < complexification_and_tensor_lift f := by linarith
    positivity
  have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ |((eval_two_var (homogenization_diophantine_bounds.homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y : ℤ) : ℝ)| := by
    have := Int.one_le_abs hF0
    rw [← Int.cast_abs]
    exact_mod_cast this
  rw [div_le_iff₀ abs_norm_pos_2]
  calc (1 : ℝ) ≤ |((eval_two_var (homogenization_diophantine_bounds.homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y : ℤ) : ℝ)| := house_one_le_one_house_function_and_theta_polynomials
    _ ≤ (y : ℝ) ^ d * (d * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d * |α - x / y|) :=
        liouville_type_inequality hfd hd hirr hα hy h1
    _ = |α - x / y| * ((d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d * (y : ℝ) ^ d) := by ring

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
