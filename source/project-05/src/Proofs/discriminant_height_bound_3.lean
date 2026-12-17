module
public import Proofs.height_discriminant_bounds_3

@[expose] public section

namespace valuation_height_bounds_4

private lemma elliptic_curve_discriminant_absolute_bound (A B : ℤ) :
    |(elliptic_curve_discriminant A B : ℝ)| ≤ (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2) ^ 6 := by
  set M := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have h1 : (|A| : ℝ) ^ 3 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : (2 : ℝ) ≤ M := le_max_right _ _
  have hD : |(elliptic_curve_discriminant A B : ℝ)| ≤ 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
    unfold elliptic_curve_discriminant
    push_cast
    calc |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| ≤ |4 * (A : ℝ) ^ 3| + |27 * (B : ℝ) ^ 2| :=
          abs_add_le _ _
      _ = 4 * |(A : ℝ)| ^ 3 + 27 * (B : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (B : ℝ))]
          norm_num
  have h32 : (32 : ℝ) ≤ M ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ M ^ 5 := pow_le_pow_left₀ (by norm_num) h3 5
  calc |(elliptic_curve_discriminant A B : ℝ)| ≤ 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := hD
    _ ≤ 32 * M := by linarith
    _ ≤ M ^ 5 * M := by nlinarith
    _ = M ^ 6 := by ring

private lemma log_discriminant_bound_valuation_height_bounds_5_2 (A B : ℤ) (hD : elliptic_curve_discriminant A B ≠ 0) :
    Real.log |(elliptic_curve_discriminant A B : ℝ)| ≤ 6 * log_height_bound_valuation_height_bounds_5_3 A B := by
  have hpos : 0 < |(elliptic_curve_discriminant A B : ℝ)| := abs_pos.mpr (by exact_mod_cast hD)
  calc Real.log |(elliptic_curve_discriminant A B : ℝ)|
      ≤ Real.log ((max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2) ^ 6) :=
        Real.log_le_log hpos (elliptic_curve_discriminant_absolute_bound A B)
    _ = 6 * log_height_bound_valuation_height_bounds_5_3 A B := by
        rw [Real.log_pow, log_height_bound_valuation_height_bounds_5_3]
        norm_num

theorem canonical_height_to_log_discriminant_bound : conclusion_prop_f := by
  rintro c ⟨hc, h⟩
  refine ⟨by positivity, fun A B hD hR P hP => ?_⟩
  calc c / 6 * Real.log |(elliptic_curve_discriminant A B : ℝ)| ≤ c / 6 * (6 * log_height_bound_valuation_height_bounds_5_3 A B) :=
        mul_le_mul_of_nonneg_left (log_discriminant_bound_valuation_height_bounds_5_2 A B hD) (by positivity)
    _ = c * log_height_bound_valuation_height_bounds_5_3 A B := by ring
    _ ≤ canonical_height_valuation_height_bounds_5_3 P := h A B hD hR P hP

end valuation_height_bounds_4

end
