module

public import Mathlib

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.coprime_edge_log_sum_bounds

theorem bound_N_times_T_inv (shifted_distance_log_sum_bound : ℝ) {k pair_relation_def a H : ℕ} (hk : 1 ≤ k) (r_nonneg : 1 ≤ pair_relation_def) (ha : 1 ≤ a) (hH : 1 ≤ H) {SL : ℝ}
    (sl_condition : SL ≤ k * (k * Real.log (2 * H))) :
    (k * (2 * pair_relation_def : ℕ) ^ 2 * Real.log 4 + shifted_distance_log_sum_bound * (k * (2 * pair_relation_def) : ℕ) * Real.log (2 * (k * (2 * pair_relation_def) : ℕ))) +
        Real.log a * (k * pair_relation_def) + 2 * (2 * pair_relation_def : ℕ) * SL +
        2 * Real.log (Real.exp 1 * k) * ((2 * pair_relation_def : ℕ) * ((k * (2 * pair_relation_def)) : ℕ)) ≤
      (max shifted_distance_log_sum_bound 0 + 5) * k * (2 * pair_relation_def : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        (max shifted_distance_log_sum_bound 0 + 5) * k ^ 2 * (2 * pair_relation_def : ℕ) * Real.log (2 * a * H * k * (2 * pair_relation_def : ℕ)) := by
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have transition_matrix_existence : (0 : ℝ) < k := by linarith
  have valuation_compat : (2 : ℝ) ≤ ((2 * pair_relation_def : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * pair_relation_def)
  have h_pair_def_le_double : (pair_relation_def : ℝ) ≤ ((2 * pair_relation_def : ℕ) : ℝ) := by exact_mod_cast (by omega : pair_relation_def ≤ 2 * pair_relation_def)
  have pair_relation_nonneg : (0 : ℝ) ≤ pair_relation_def := by positivity
  have h_n_inl : (((k * (2 * pair_relation_def)) : ℕ) : ℝ) = k * ((2 * pair_relation_def : ℕ) : ℝ) := by push_cast; ring
  have imaginary_part_inequality : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have one_le_h : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set R : ℝ := ((2 * pair_relation_def : ℕ) : ℝ) with hR
  set L1 := Real.log (Real.exp 1 * k) with l1_def
  set L2 := Real.log (2 * a * H * k * R) with helper_result
  have h_k_le_d : (1 : ℝ) ≤ k * R := one_le_mul_of_one_le_of_one_le from_membership (by linarith)
  have h_one_le_product_6 : (1 : ℝ) ≤ H * (k * R) := one_le_mul_of_one_le_of_one_le one_le_h h_k_le_d
  have h_det_norm_lower_bound : 2 * a * H * k * R = 2 * a * (H * (k * R)) := by ring
  have helper_first : Real.log a ≤ L2 := Real.log_le_log (by linarith) (by rw [h_det_norm_lower_bound]; nlinarith)
  have log_two_h_le_l2 : Real.log (2 * H) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * H) * (a * (k * R)) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * (k * R) := one_le_mul_of_one_le_of_one_le imaginary_part_inequality h_k_le_d
    nlinarith
  have log_two_kr_le_l2 : Real.log (2 * (k * R)) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * (k * R)) * (a * H) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * H := one_le_mul_of_one_le_of_one_le imaginary_part_inequality one_le_h
    nlinarith
  have h_log_nonneg_32 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ L2 := h_log_nonneg_32.trans log_two_h_le_l2
  have h_mem_cast : 0 ≤ Real.log (2 * (k * R)) := Real.log_nonneg (by linarith)
  have complexification_tensor_lift : 1 ≤ L1 := by
    rw [l1_def, Real.log_mul (Real.exp_pos 1).ne' transition_matrix_existence.ne', Real.log_exp]
    linarith [Real.log_nonneg from_membership]
  have h_log_four : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  rw [h_n_inl]
  have e2 : 2 * L1 * (R * (k * R)) = 2 * (k * R ^ 2 * L1) := by ring
  rw [e2]
  have g1 : k * R ^ 2 * Real.log 4 ≤ 3 * (k * R ^ 2 * L1) := by
    have := mul_le_mul_of_nonneg_left (h_log_four.trans (by linarith : (3 : ℝ) ≤ 3 * L1))
      (by positivity : (0 : ℝ) ≤ k * R ^ 2)
    linarith
  have degree_le_x : (k : ℝ) * R ≤ k ^ 2 * R := by
    have h : (k : ℝ) ≤ k ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right transition_matrix_existence.le from_membership
    exact mul_le_mul_of_nonneg_right h (by linarith)
  have hx0 : 0 ≤ k * R * Real.log (2 * (k * R)) := mul_nonneg (by positivity) h_mem_cast
  have hx1 : k * R * Real.log (2 * (k * R)) ≤ k ^ 2 * R * L2 := by
    have h1 := mul_le_mul_of_nonneg_left log_two_kr_le_l2 (by positivity : (0 : ℝ) ≤ k * R)
    have h2 := mul_le_mul_of_nonneg_right degree_le_x hL2
    linarith
  have g2 : shifted_distance_log_sum_bound * (k * R) * Real.log (2 * (k * R)) ≤ max shifted_distance_log_sum_bound 0 * (k ^ 2 * R * L2) := by
    have h3 := mul_le_mul_of_nonneg_right (le_max_left shifted_distance_log_sum_bound 0) hx0
    have h4 := mul_le_mul_of_nonneg_left hx1 (le_max_right shifted_distance_log_sum_bound 0)
    linarith
  have eta2_over_eta3_cubed : Real.log a * (k * pair_relation_def) ≤ k ^ 2 * R * L2 := by
    have h1 : (k : ℝ) * pair_relation_def ≤ k ^ 2 * R := (mul_le_mul_of_nonneg_left h_pair_def_le_double transition_matrix_existence.le).trans degree_le_x
    have := mul_le_mul helper_first h1 (by positivity) hL2
    linarith
  have analytic_zeta_polynomial_dependence_result : 2 * R * SL ≤ 2 * (k ^ 2 * R * L2) := by
    have h1 : SL ≤ k ^ 2 * L2 := by
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left log_two_h_le_l2 transition_matrix_existence.le) transition_matrix_existence.le
      have e : (k : ℝ) * (k * L2) = k ^ 2 * L2 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * R)
    linarith
  have integer_null_vector_existence_result : 0 ≤ max shifted_distance_log_sum_bound 0 * (k * R ^ 2 * L1) := mul_nonneg (le_max_right _ _) (by positivity)
  have auxiliary_lie_divisor_coefficient_bound : 0 ≤ k ^ 2 * R * L2 := mul_nonneg (by positivity) hL2
  linarith

end spectral_character_approximation.arithmetic_geometry_heights.coprime_edge_log_sum_bounds
