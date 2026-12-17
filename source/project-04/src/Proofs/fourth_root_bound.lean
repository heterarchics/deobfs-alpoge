module
public import Proofs.modular_invariant_axioms

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma effective_bound_at_least_ten_pow_twelve (d D : ℕ) (h : ℝ) (hd : 1 ≤ d) (hD : 1 ≤ D) (hh : 0 ≤ h) :
    (10 : ℝ) ^ 12 ≤ non_cm_effective_bound d D h := by
  unfold non_cm_effective_bound
  set b : ℝ := 10 ^ 12 * (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 * (h + 1) ^ 2 with hb
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h7 : (1 : ℝ) ≤ (d : ℝ) ^ 7 := one_le_pow₀ hd'
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have h_pow_bound_6 : (1 : ℝ) ≤ 144 ^ (2 * d) := one_le_pow₀ (by norm_num)
  have h_d8_ge_one : (1 : ℝ) ≤ (D : ℝ) ^ 8 := one_le_pow₀ hD'
  have h_infimum : (1 : ℝ) ≤ (h + 1) ^ 2 := one_le_pow₀ (by linarith)
  have growth_bound_result : (10 : ℝ) ^ 12 ≤ b := by
    have h_ineq_72 : (1 : ℝ) ≤ (d : ℝ) ^ 7 * 2 ^ d := one_le_mul_of_one_le_of_one_le h7 h2
    have term_uywcsn : (1 : ℝ) ≤ (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) :=
      one_le_mul_of_one_le_of_one_le h_ineq_72 h_pow_bound_6
    have h_degree_lower_bound : (1 : ℝ) ≤ (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 :=
      one_le_mul_of_one_le_of_one_le term_uywcsn h_d8_ge_one
    have cubic_diophantine_bound_for_helper_fn : (1 : ℝ) ≤ (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 * (h + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le h_degree_lower_bound h_infimum
    have : b = 10 ^ 12 * ((d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 * (h + 1) ^ 2) := by
      rw [hb]; ring
    rw [this]
    nlinarith
  calc (10 : ℝ) ^ 12 ≤ b := growth_bound_result
    _ = b ^ 1 := (pow_one b).symm
    _ ≤ b ^ (4 * d) := pow_le_pow_right₀ (by linarith) (by omega)

private lemma log_cubed_lower_bound (p : ℕ) (hp : 2 ≤ p) : (1 / 4 : ℝ) < log p ^ 3 := by
  have h2 : log 2 ≤ log (p : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  have h_log_p_gt : (0.69 : ℝ) < log p := by linarith [Real.log_two_gt_d9]
  have h3 : (0.69 : ℝ) ^ 3 < log p ^ 3 := pow_lt_pow_left₀ h_log_p_gt (by norm_num) (by norm_num)
  norm_num at h3 ⊢
  linarith

theorem fourth_root_bound_via_opaque_expr (d D : ℕ) (h : ℝ) (p : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hh : 0 ≤ h) (hp : 2 ≤ p) (hle : (p : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * non_cm_effective_bound d D h) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * non_cm_effective_bound d D h * (h + log p ^ 3) := by
  set B := non_cm_effective_bound d D h with hB
  set X := h + log (p : ℝ) ^ 3 with hX
  have h_ten_pow_bound : (10 : ℝ) ^ 12 ≤ B := effective_bound_at_least_ten_pow_twelve d D h hd hD hh
  have four_a_sq_bound : (1 / 4 : ℝ) < X := by have := log_cubed_lower_bound p hp; rw [hX]; linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_diff_at_zero_2 : (1 / 4 : ℝ) ≤ d * X := by nlinarith
  have h3 : (3 : ℝ) ≤ 10 ^ 40 * d * X := by nlinarith
  calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * B := hle
    _ ≤ (10 ^ 40 * d * X) * B := mul_le_mul_of_nonneg_right h3 (by linarith)
    _ = 10 ^ 40 * d * B * X := by ring

theorem fourth_root_bound_small_p (d D : ℕ) (h : ℝ) (p : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hh : 0 ≤ h) (hp : 2 ≤ p) (hp' : p < 1000) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * non_cm_effective_bound d D h * (h + log p ^ 3) := by
  have h_p_lt_1000 : (p : ℝ) < 1000 := by exact_mod_cast hp'
  have h_p_le_bound : (p : ℝ) ≤ (6 : ℝ) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
    linarith
  have reduction_coordinate_height_dichotomy : ((6 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 6 := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have h_ten_pow_bound : (10 : ℝ) ^ 12 ≤ non_cm_effective_bound d D h := effective_bound_at_least_ten_pow_twelve d D h hd hD hh
  apply fourth_root_bound_via_opaque_expr d D h p hd hD hh hp
  calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ ((6 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h_p_le_bound (by norm_num)
    _ = 6 := reduction_coordinate_height_dichotomy
    _ ≤ 3 * non_cm_effective_bound d D h := by linarith

theorem fourth_root_bound_via_l (d D : ℕ) (h : ℝ) (p l : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D) (hh : 0 ≤ h)
    (hp : 2 ≤ p) (hl : 5 ≤ l) (valuation_bound_11 : (l : ℝ) ≤ non_cm_effective_bound d D h)
    (cl_plus_aj_bound : (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ : ℝ) * log l ≤ 10 ^ 34 * d * (h + log p ^ 3)) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * non_cm_effective_bound d D h * (h + log p ^ 3) := by
  set B := non_cm_effective_bound d D h with hB
  set X := h + log (p : ℝ) ^ 3 with hX
  set y := (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) with hy
  have h_ten_pow_bound : (10 : ℝ) ^ 12 ≤ B := effective_bound_at_least_ten_pow_twelve d D h hd hD hh
  have four_a_sq_bound : (1 / 4 : ℝ) < X := by have := log_cubed_lower_bound p hp; rw [hX]; linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_norm_bound_12 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have nonvanishing_log_representation : 1 < log (l : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hK0 : (0 : ℝ) ≤ (⌊y⌋₊ : ℝ) := Nat.cast_nonneg _
  have hK : (⌊y⌋₊ : ℝ) ≤ 10 ^ 34 * d * X :=
    le_trans (le_mul_of_one_le_right hK0 nonvanishing_log_representation.le) cl_plus_aj_bound
  have y_hyp : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have h_last_bound_2 : (0 : ℝ) < 3 * l := by linarith
  have second_component_5 : (p : ℝ) ^ (1 / 4 : ℝ) = 3 * l * y := by
    rw [hy]
    field_simp
  have d_x_nonneg : (0 : ℝ) ≤ d * X := by nlinarith
  have h_diff_at_zero_2 : (1 : ℝ) ≤ 4 * (d * X) := by nlinarith
  have h1 : (p : ℝ) ^ (1 / 4 : ℝ) < 3 * l * (10 ^ 34 * d * X + 1) := by
    rw [second_component_5]
    exact mul_lt_mul_of_pos_left (by linarith) h_last_bound_2
  have h2 : 3 * (l : ℝ) * (10 ^ 34 * d * X + 1) ≤ 3 * B * (10 ^ 34 * d * X + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
  have h3 : 3 * B * (10 ^ 34 * d * X + 1) ≤ 3 * B * ((10 ^ 34 + 4) * (d * X)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h4 : 3 * (10 ^ 34 + 4) * (d * X * B) ≤ (10 : ℝ) ^ 40 * (d * X * B) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h5 : 3 * B * ((10 ^ 34 + 4) * (d * X)) = 3 * (10 ^ 34 + 4) * (d * X * B) := by ring
  have reduction_coordinate_height_dichotomy : (10 : ℝ) ^ 40 * (d * X * B) = 10 ^ 40 * d * B * X := by ring
  linarith

end valuation_height_bounds_4
