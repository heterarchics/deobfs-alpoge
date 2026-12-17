import Mathlib
import Proofs.schining_analytic_continuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness

open abc_analytic_foundation

theorem matrix_entry_bound_bounded_height_finiteness.linear_fraction_bounds {B X a b c d x y u v : ℝ} (hB : 1 ≤ B) (hX : 1 ≤ X) (hy : 1 / 2 ≤ y) (hx : |x| ≤ B)
    (ratio_le_sum_cross : 1 / 2 ≤ v) (hu : |u| ≤ B) (h1 : a * x + b = u * (c * x + d) - v * (c * y))
    (h2 : a * y = u * (c * y) + v * (c * x + d)) (h3 : a * d - b * c ≤ X)
    (h4 : (c = 0 ∧ |a| ≤ X ∧ |d| ≤ X) ∨ 1 ≤ |c|) :
    |c| ≤ 2 * X ∧ |a| ≤ 4 * B * X ∧ |d| ≤ 4 * B * X ∧ |b| ≤ 7 * B ^ 2 * X := by
  obtain ⟨p, rfl⟩ : ∃ p, d = p - x * c := ⟨d + x * c, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q, a = q + u * c := ⟨a - u * c, by ring⟩
  obtain rfl : b = u * p - v * y * c - x * (q + u * c) := by linarith
  have h5 : |c| ≤ 2 * X ∧ |p| ≤ 2 * X ∧ |q| ≤ 2 * X ∧ v * y * |c| ≤ X := by
    rcases h4 with ⟨rfl, h4, h5⟩ | h4
    · simp only [mul_zero, add_zero, sub_zero, abs_zero] at h4 h5 ⊢
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have e1 : q * y = v * p := by linarith
    have e2 : 0 ≤ p * q := le_of_mul_le_mul_right (a := y) (by
      rw [zero_mul, mul_assoc, e1, mul_left_comm]; exact mul_nonneg (by linarith) (mul_self_nonneg p))
      (by linarith)
    have phi_preserves_sum_condition : p * q + v * y * (|c| * |c|) ≤ X := by rw [abs_mul_abs_self]; linarith
    have bounded_rational_projection_from_linear_map : 1 / 4 ≤ v * y := by nlinarith
    have bounded_height_and_index_main_implication : v * y ≤ v * y * |c| := le_mul_of_one_le_right (by linarith) h4
    have nonzero_weight_existence_main_implication_chains_2 : v * y * |c| ≤ v * y * (|c| * |c|) := by rw [← mul_assoc]; exact le_mul_of_one_le_right (by linarith) h4
    have h_weight_3 : y ≤ 2 * X := by nlinarith
    have opaque_ten_hypothesis_implication_chain : v ≤ 2 * X := by nlinarith
    have bilinear_vanishing_main_implication := mul_le_mul (by linarith : p * q ≤ X) h_weight_3 (by linarith) (by linarith)
    have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := mul_le_mul (by linarith : p * q ≤ X) opaque_ten_hypothesis_implication_chain (by linarith) (by linarith)
    rw [mul_assoc, e1] at bilinear_vanishing_main_implication
    rw [mul_right_comm, mul_comm p, ← e1] at frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right bounded_rational_projection_from_linear_map (mul_self_nonneg |c|)],
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p]) (by linarith),
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg q]) (by linarith), by linarith⟩
  have m : ∀ {s t T : ℝ}, |s| ≤ B → |t| ≤ T → |s * t| ≤ B * T := fun h h' =>
    (abs_mul _ _).trans_le (mul_le_mul h h' (abs_nonneg _) (by linarith))
  have reduction_coordinate_height_dichotomy : X ≤ B * X := le_mul_of_one_le_left (by linarith) hB
  have h7 : |q + u * c| ≤ 4 * B * X := (abs_add_le _ _).trans (by linarith [m hu h5.1, h5.2.2.1])
  refine ⟨h5.1, h7, (abs_sub _ _).trans (by linarith [m hx h5.1, h5.2.1]), (abs_sub _ _).trans ?_⟩
  have z_sub_x_ne_zero := abs_sub (u * p) (v * y * c)
  rw [abs_mul (v * y), abs_of_nonneg (by positivity : 0 ≤ v * y)] at z_sub_x_ne_zero
  linarith [m hu h5.2.1, m hx h7, h5.2.2.2, mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (by linarith : 0 ≤ B)]

theorem linear_fraction_bounds_alias : matrix_entry_bound_bounded_height_finiteness := by
  rintro B X z w g hB hX h1 h2 h3 h4 ⟨h5, reduction_coordinate_height_dichotomy⟩ h7
  rw [Matrix.det_fin_two] at h5 h7
  obtain ⟨e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map⟩ := matrix_entry_bound_bounded_height_finiteness.linear_fraction_bounds (a := g 0 0) (b := g 0 1) (c := g 1 0) (d := g 1 1) hB hX h1 h2 h3 h4
    (by simpa using congrArg Complex.re reduction_coordinate_height_dichotomy) (by simpa using congrArg Complex.im reduction_coordinate_height_dichotomy) (by exact_mod_cast h7) (by
      by_cases h : g 1 0 = 0
      · rw [h, mul_zero, sub_zero] at h5 h7
        rw [← abs_of_pos h5, abs_mul] at h7
        have f1 := le_mul_of_one_le_right (abs_nonneg (g 0 0)) (Int.one_le_abs (right_ne_zero_of_mul h5.ne'))
        have f2 := le_mul_of_one_le_left (abs_nonneg (g 1 1)) (Int.one_le_abs (left_ne_zero_of_mul h5.ne'))
        exact .inl ⟨by simp [h], le_trans (by exact_mod_cast f1) h7, le_trans (by exact_mod_cast f2) h7⟩
      · exact .inr (by exact_mod_cast Int.one_le_abs h))
  have z_sub_x_ne_zero : X ≤ B * X := le_mul_of_one_le_left (by linarith) hB
  have h_sub_ne_zero : B * X ≤ B * (B * X) := le_mul_of_one_le_left (by linarith) hB
  have eval_sum_result : B * (B * X) ≤ B * (B * X) * X := le_mul_of_one_le_right (by linarith) hX
  simp only [Fin.forall_fin_two]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end bounded_height_finiteness
