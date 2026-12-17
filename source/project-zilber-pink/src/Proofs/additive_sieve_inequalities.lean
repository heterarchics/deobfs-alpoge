module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

theorem chain_of_inequalities_additive_combinatorics_sieve {S L l P k : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (h_finrank_le_s : L ^ 40 ≤ S) (hl : S ^ 60 ≤ l)
    (h_root_subfield : l ^ 2 ≤ P) (log_witness_bound : Real.log P ≤ L) (k_at_least_three : 3 ≤ k) (algebra_map_mem_2 : k ≤ L ^ 2) :
    k ≤ P ∧ 2 * l < P ∧ 4 * k * l * √(Real.log P) / P ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * L ^ 2 + 6 ≤ S ^ 7 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have complexification_tensor_lift_2 : (1 : ℝ) ≤ L := by linarith
  have h_l_sq_le_s : L ^ 2 ≤ S := le_trans (pow_le_pow_right₀ complexification_tensor_lift_2 (by norm_num)) h_finrank_le_s
  have h_cube_le_s : L ^ 3 ≤ S := le_trans (pow_le_pow_right₀ complexification_tensor_lift_2 (by norm_num)) h_finrank_le_s
  have h_s_le_sq : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  have h_le_self_pow_3 : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
  have s_pow_le_l : 4 * S ^ 2 ≤ S ^ 60 := by
    have h : S ^ 60 = S ^ 58 * S ^ 2 := by ring
    rw [h]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ S) 2]
  have h_smooth_number_bound : 4 * S ^ 2 ≤ l := le_trans s_pow_le_l hl
  have h_l_ge_100 : 100 ≤ l := by nlinarith
  have h_last_bound_4 : 0 < l := by linarith
  have hll : l ≤ l ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hP0 : 0 < P := by linarith
  have h_log_nonneg_29 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hsq : √(Real.log P) ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have exists_compatible_beta : 4 * k * √(Real.log P) ≤ l := by
    have h : k * √(Real.log P) ≤ L ^ 2 * L :=
      mul_le_mul algebra_map_mem_2 hsq (Real.sqrt_nonneg _) (by positivity)
    have h3 : L ^ 2 * L = L ^ 3 := by ring
    nlinarith
  refine ⟨by linarith, by nlinarith, ?_, ?_, ?_⟩
  · rw [div_le_one hP0]
    calc 4 * k * l * √(Real.log P) = l * (4 * k * √(Real.log P)) := by ring
      _ ≤ l * l := mul_le_mul_of_nonneg_left exists_compatible_beta h_last_bound_4.le
      _ = l ^ 2 := by ring
      _ ≤ P := h_root_subfield
  · rw [inv_eq_one_div, div_le_div_iff₀ h_last_bound_4 (by positivity)]
    linarith
  · have h2 : 10000 ≤ S ^ 2 := by nlinarith
    have reduction_coordinate_height_dichotomy : S ^ 2 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
    have h7 : S ^ 7 = S ^ 6 * S := by ring
    rw [h7]
    nlinarith

end additive_combinatorics_sieve
