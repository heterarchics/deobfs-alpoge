import Proofs.height_factorization_bounds

open NumberField Module
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2.filtration_height_bounds

namespace geometric_height_bound_statements

theorem log_discriminant_number_field_identity (F : Type) [Field F] [NumberField F] :
    Real.log (number_field_height_bound_filtration_height_bounds F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold number_field_height_bound_filtration_height_bounds
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem discriminant_number_field_positive (F : Type) [Field F] [NumberField F] : 0 < number_field_height_bound_filtration_height_bounds F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold number_field_height_bound_filtration_height_bounds
  positivity

end geometric_height_bound_statements

open geometric_height_bound_statements in
theorem height_inequality_chain_from_bound_properties (h : properties_algebraic_number_theory_minkowski) : height_inequality_chain := by
  intro F _ _ B k J hk left_kernel_of_one_minus_eps
  obtain ⟨hb, hmono, -, ideal_restriction_norm_bound, -⟩ := h F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (degree_bound_sq_filtration_height_bounds k) := Nat.cast_nonneg _
  have hq : (explicit_growth_bound B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (degree_bound_sq_filtration_height_bounds k) + 1) := by
    simp only [explicit_growth_bound, degree_bound_sq_filtration_height_bounds]
    push_cast
    ring
  have integral_valued_implies_bounded_denominator : 100 * ((B (degree_bound_sq_filtration_height_bounds k) : ℝ) + 1) ≤ explicit_growth_bound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (degree_bound_sq_filtration_height_bounds k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have norm_inv_two_rat_le_one : 100 * (k : ℝ) ≤ explicit_growth_bound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have h_q_plus_one_bound : 1 ≤ explicit_growth_bound B k := by
    have : (1 : ℝ) ≤ explicit_growth_bound B k := by linarith
    exact_mod_cast this
  have h_norm_bound_13 := ideal_restriction_norm_bound (explicit_growth_bound B k) 1 h_q_plus_one_bound
  rw [pow_one] at h_norm_bound_13
  have hab : 0 ≤ Real.log (finrank ℚ F) * normalized_log_discriminant_algebraic_number_theory_minkowski F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F ≤ (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    nlinarith
  have neg_j_tau_product : (explicit_growth_bound B k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ J := by
    linarith
  have h_pow_bound_3 : 100 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤
      (explicit_growth_bound B k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have j_squared_eq_neg_one : 0 < J := by linarith
  have hμ := discriminant_number_field_positive F
  have h_log_disc_identity := log_discriminant_number_field_identity F
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_log_nine_le_eight : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have complexification_tensor_lift_2 : Real.log (9 * number_field_height_bound_filtration_height_bounds F) ≤ 9 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, j_squared_eq_neg_one, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp hb
    unfold number_field_height_bound_filtration_height_bounds
    nlinarith
  · have hle : B (degree_bound_sq_filtration_height_bounds k) ≤ explicit_growth_bound B k := by
      have : (B (degree_bound_sq_filtration_height_bounds k) : ℝ) ≤ explicit_growth_bound B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (degree_bound_sq_filtration_height_bounds k) : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤
        (explicit_growth_bound B k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤
        (explicit_growth_bound B k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2.filtration_height_bounds
