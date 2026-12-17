module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace spectral_character_approximation.product_metric_distance_bounds

theorem triple_bound_NA_Sc {S A β N Sc P : ℝ} (hS : 100 ≤ S) (hA : 1 ≤ A) (hβ : 1 ≤ β) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * S) (hSc : 1 ≤ Sc) (hP : P = Sc * S ^ 2) :
    2 * (N * (A + 2)) ≤ A ^ 2 * Sc * S ^ 8 ∧
    N * (β * A) + 2000 * N * (N * (A + 2)) * Real.log (2 * (N * (A + 2)) / P⁻¹) ≤ β * (A ^ 2 * Sc * S ^ 8) ∧
    8 * (N * (A + 2)) * N ^ 3 * (β * (A ^ 2 * Sc * S ^ 8)) ≤ β * (A ^ 3 * Sc * S ^ 14) := by
  have hS0 : 0 < S := by linarith
  have h_poly_coeff_nonneg : 0 < A := by linarith
  have valuation_bound_submodule_2 : 0 < N := by linarith
  have h_finite_support : N * (A + 2) ≤ 6 * S * A := by
    calc N * (A + 2) ≤ (2 * S) * (3 * A) := mul_le_mul hN (by linarith) (by positivity) (by positivity)
      _ = 6 * S * A := by ring
  have h_pos_product_2 : 0 < N * (A + 2) := by positivity
  have h_pair_data : S ≤ S ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have valuation_subring_integrality_6 : 12 * S ≤ S ^ 8 := by
    have : S ^ 8 = S * S ^ 7 := by ring
    nlinarith
  have exp_cancel : A ≤ A ^ 2 * Sc := by nlinarith
  have ring_hom_row_transfer_2 : S ≤ S ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have det_diophantine : 10 ^ 6 ≤ S ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) hS _
    norm_num at this ⊢; linarith
  refine ⟨?_, ?_, ?_⟩
  · calc 2 * (N * (A + 2)) ≤ 12 * S * A := by linarith
      _ ≤ S ^ 8 * (A ^ 2 * Sc) := mul_le_mul valuation_subring_integrality_6 exp_cancel h_poly_coeff_nonneg.le (by positivity)
      _ = A ^ 2 * Sc * S ^ 8 := by ring
  · set u := A ^ 2 * Sc * S ^ 5 with hu
    have hu0 : 0 ≤ u := by positivity
    have hx : 2 * (N * (A + 2)) / P⁻¹ ≤ 12 * A * Sc * S ^ 3 := by
      rw [div_inv_eq_mul, hP]
      calc 2 * (N * (A + 2)) * (Sc * S ^ 2) ≤ 2 * (6 * S * A) * (Sc * S ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 12 * A * Sc * S ^ 3 := by ring
    have hx0 : 0 < 2 * (N * (A + 2)) / P⁻¹ := by rw [hP]; positivity
    have nonvanishing_log_representation : Real.log (2 * (N * (A + 2)) / P⁻¹) ≤ 12 * A * Sc * S ^ 3 := by
      have := Real.log_le_sub_one_of_pos hx0
      linarith
    have h1 : 2000 * N * (N * (A + 2)) * Real.log (2 * (N * (A + 2)) / P⁻¹) ≤ 288000 * u := by
      calc 2000 * N * (N * (A + 2)) * Real.log (2 * (N * (A + 2)) / P⁻¹)
          ≤ 2000 * N * (N * (A + 2)) * (12 * A * Sc * S ^ 3) :=
            mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
        _ ≤ 2000 * (2 * S) * (6 * S * A) * (12 * A * Sc * S ^ 3) := by
            gcongr
        _ = 288000 * u := by rw [hu]; ring
    have h2 : N * (β * A) ≤ 2 * β * u := by
      have hSA : S * A ≤ u := by
        rw [hu]
        calc S * A ≤ S ^ 5 * (A ^ 2 * Sc) := mul_le_mul ring_hom_row_transfer_2 exp_cancel h_poly_coeff_nonneg.le (by positivity)
          _ = A ^ 2 * Sc * S ^ 5 := by ring
      calc N * (β * A) ≤ (2 * S) * (β * A) := mul_le_mul_of_nonneg_right hN (by positivity)
        _ = 2 * β * (S * A) := by ring
        _ ≤ 2 * β * u := mul_le_mul_of_nonneg_left hSA (by positivity)
    have h3 : 288000 * u ≤ β * (288000 * u) := le_mul_of_one_le_left (by positivity) hβ
    have h4 : 288002 * u ≤ A ^ 2 * Sc * S ^ 8 := by
      have : A ^ 2 * Sc * S ^ 8 = u * S ^ 3 := by rw [hu]; ring
      rw [this]
      nlinarith
    have h5 : β * (288002 * u) ≤ β * (A ^ 2 * Sc * S ^ 8) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have reduction_coordinate_height_dichotomy : β * (288002 * u) = 2 * β * u + β * (288000 * u) := by ring
    linarith
  · have h_scaled_bound_8 : N ^ 3 ≤ 8 * S ^ 3 := by
      have : N ^ 3 ≤ (2 * S) ^ 3 := pow_le_pow_left₀ valuation_bound_submodule_2.le hN _
      nlinarith
    have corollary_Q : 0 ≤ β * (A ^ 2 * Sc * S ^ 8) := by positivity
    calc 8 * (N * (A + 2)) * N ^ 3 * (β * (A ^ 2 * Sc * S ^ 8))
        ≤ 8 * (6 * S * A) * (8 * S ^ 3) * (β * (A ^ 2 * Sc * S ^ 8)) := by gcongr
      _ = 384 * (β * (A ^ 3 * Sc * S ^ 12)) := by ring
      _ ≤ S ^ 2 * (β * (A ^ 3 * Sc * S ^ 12)) := by
          gcongr
          nlinarith
      _ = β * (A ^ 3 * Sc * S ^ 14) := by ring

end spectral_character_approximation.product_metric_distance_bounds
