import Mathlib

namespace bounded_height_framework.algebraic_number_theory_minkowski

theorem real_parameter_inequalities_algebraic_number_theory_minkowski {a k n₀ w : ℕ} {B D L h : ℝ} (ha : 1 ≤ a) (hk : 16 * a ≤ k) (hn : n₀ + 1 ≤ k) (hw : w ≤ k)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 1 ≤ L) (hh : 4 * (k * (D + 1) * (B + 1)) * L ≤ h) :
    0 < 8 * a * h ∧ L ≤ h ∧ B * L ≤ 8 * a * h ∧ (h + L) / (8 * a * h) * a ≤ 1 / 4 ∧
      (h + L) / (8 * a * h) * n₀ + 1 / k ≤ (n₀ + 1 : ℕ) * ((h - L) / (8 * a * h)) ∧
      D * (1 + L) + 2 * w * (h + L) ≤ k * (8 * a * h) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hk' : (16 : ℝ) * a ≤ k := by exact_mod_cast hk
  have hn' : (n₀ : ℝ) + 1 ≤ k := by exact_mod_cast hn
  have hw' : (w : ℝ) ≤ k := by exact_mod_cast hw
  have from_membership : (16 : ℝ) ≤ k := by linarith
  have hP1 : (k : ℝ) ≤ k * (D + 1) * (B + 1) := by
    have : (1 : ℝ) ≤ (D + 1) * (B + 1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith
  have hP2 : 16 * (D + 1) ≤ k * (D + 1) * (B + 1) := by
    have : (D + 1) ≤ (D + 1) * (B + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
    nlinarith
  have h_theta : 16 * (B + 1) ≤ k * (D + 1) * (B + 1) := by
    have : (B + 1) ≤ (D + 1) * (B + 1) := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith
  have l_pos : (0 : ℝ) ≤ L := by linarith
  have algebra_map_mem_2 : 4 * k * L ≤ h := le_trans (by nlinarith) hh
  have hDL : 64 * (D + 1) * L ≤ h := le_trans (by nlinarith) hh
  have h_alg_indep_basis : 64 * (B + 1) * L ≤ h := le_trans (by nlinarith) hh
  have h_l_bound : L ≤ h := by nlinarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have left_kernel_of_one_minus_eps : 0 < 8 * a * h := by positivity
  refine ⟨left_kernel_of_one_minus_eps, h_l_bound, by nlinarith, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ left_kernel_of_one_minus_eps]
    nlinarith
  · have transition_matrix_existence : (0 : ℝ) < k := by linarith
    have e : (h + L) / (8 * a * h)    * n₀ + 1 / k = (n₀ * (h + L) + 8 * a * h / k) / (8 * a * h) := by
      field_simp
    rw [e, mul_div_assoc', div_le_div_iff_of_pos_right left_kernel_of_one_minus_eps]
    have h1 : 8 * a * h / k ≤ h /     2 := by
      rw [div_le_iff₀ transition_matrix_existence]
      nlinarith
    push_cast
    nlinarith
  · have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    have e1 : D * (1 + L) ≤ h := by nlinarith [mul_le_mul_of_nonneg_left hL hD]
    have e2 : 2 * w * (h + L) ≤ 4 * k * h := by nlinarith [mul_le_mul_of_nonneg_left h_l_bound hw0]
    have h_coeff_integrality : (0 : ℝ) ≤ k * h := by positivity
    have eval_rename_sum_inr_eq_aeval_map : 8 * k * h ≤ k * (8 * a * h) := by nlinarith [mul_le_mul_of_nonneg_left ha' h_coeff_integrality]
    nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski
