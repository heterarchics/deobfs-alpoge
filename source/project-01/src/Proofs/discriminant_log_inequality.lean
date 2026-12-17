import Proofs.lattice_basis_filtration

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module

private lemma discriminant_log_nonneg_valuation_height_bounds_5 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma log_polynomial_bound_witt_vector_valuation_filtration_3 {n : ℕ} (hn : 0 < n) :
    Real.log (2 * n * n * 2 ^ n) ≤ 2 * n + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have log_le_log_height : Real.log n ≤ n / 2 - 1 + Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 2 by positivity)
    rw [Real.log_div hn'.ne' (by norm_num)] at h
    linarith
  have exp_nilpotent_intertiner : Real.log (2 * n * n * 2 ^ n) = Real.log 2 + Real.log n + Real.log n + n * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hn'.ne',
      Real.log_mul (by norm_num) hn'.ne', Real.log_pow]
  rw [exp_nilpotent_intertiner]
  nlinarith

theorem number_field_discriminant_inequality : dimension_discriminant_inequality := by
  intro F _ _ n m hn hnm
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with d_finrank
  set discr_log_bound_height_bound_monomial_system : ℝ := Real.log |(NumberField.discr F : ℝ)| with h_log_d_le_e
  have hd : (1 : ℝ) ≤ d := by
    have : 0 < finrank ℚ F := finrank_pos
    rw [d_finrank]; exact_mod_cast this
  have log_le_id : 0 ≤ Real.log d := Real.log_nonneg hd
  have hD : 0 ≤ discr_log_bound_height_bound_monomial_system := discriminant_log_nonneg_valuation_height_bounds_5 F
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have height_product_bound_height_invariance_and_dependence := log_polynomial_bound_witt_vector_valuation_filtration_3 hn
  have hK : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
    have : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ n * (2 * n + 1) :=
      mul_le_mul_of_nonneg_left height_product_bound_height_invariance_and_dependence (by linarith)
    nlinarith
  have hA : (n : ℝ) / 2 * discr_log_bound_height_bound_monomial_system ≤ 2 * ((m : ℝ) + 1) ^ 2 * discr_log_bound_height_bound_monomial_system :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  have hB : d * ((n : ℝ) * Real.log (2 * n * n * 2 ^ n)) ≤ d * (2 * ((m : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have hC : 0 ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) := by positivity
  have hrhs : d * (2 * ((m : ℝ) + 1) ^ 2 * bounded_height_framework_2.algebraic_number_theory_minkowski.height_bound_constant_def F) =
      d * (2 * ((m : ℝ) + 1) ^ 2) + 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) +
        2 * ((m : ℝ) + 1) ^ 2 * discr_log_bound_height_bound_monomial_system := by
    simp only [bounded_height_framework_2.algebraic_number_theory_minkowski.height_bound_constant_def, bounded_height_framework_2.algebraic_number_theory_minkowski.normalized_log_discriminant_algebraic_number_theory_minkowski]
    rw [← d_finrank, ← h_log_d_le_e]
    field_simp
  rw [hrhs]
  linarith

end bounded_height_framework_2.witt_vector_valuation_filtration
