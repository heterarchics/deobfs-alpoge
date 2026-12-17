import Proofs.minkowski_diophantine_approx

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.atlas_data_structure
open NumberField Module bounded_height_framework.algebraic_number_theory_minkowski

namespace log_polynomial_bound

private lemma log_bound_by_polynomial_log_polynomial_bound (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have nonvanishing_log_representation : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end log_polynomial_bound

theorem minkowski_hypotheses_implies_log_bound (hC : minkowski_hypotheses) : log_polynomial_bound := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, nonvanishing_log_representation⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_log_nonneg_14 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := log_polynomial_bound.log_bound_by_polynomial_log_polynomial_bound q r hr
  have mixed_sub : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      height_bound_expression_diophantine_approximation_minkowski F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold height_bound_expression_diophantine_approximation_minkowski
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have second_order_expansion_identity_derivation_extension : height_bound_expression_diophantine_approximation_minkowski F * (2 + Real.log ((q : ℝ) + 1)) ≤ height_bound_expression_diophantine_approximation_minkowski F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : height_bound_expression_diophantine_approximation_minkowski F * (100 * ((q : ℝ) + r) ^ 5) ≤ height_bound_algebraic_number_theory_minkowski_2 q r F H := by
    unfold height_bound_algebraic_number_theory_minkowski_2
    rw [show (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) = height_bound_expression_diophantine_approximation_minkowski F from rfl]
    nlinarith
  exact (nonvanishing_log_representation q).trans (mixed_sub.trans (second_order_expansion_identity_derivation_extension.trans step3))

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.atlas_data_structure
