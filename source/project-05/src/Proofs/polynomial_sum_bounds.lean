import Proofs.height_bound_conjecture_2

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework

namespace polynomial_and_sum_bounds

theorem polynomial_le_two_pow_polynomial_and_sum_bounds {y : ℕ} (hy : 20 ≤ y) : (y ^ 2 + 10) * (y + 1) + 1 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h3 : 20 * n ^ 2 ≤ n ^ 3 := by
      have := Nat.mul_le_mul_right (n ^ 2) hn
      nlinarith [this]
    rw [h2]
    nlinarith [ih, hn, h3]

theorem closed_form_polynomial_and_sum_bounds (q t : ℕ) : transformed_function_qt q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [transformed_function_qt, s_q_t_bound, witt_approximation_core.shifted_composite_expr, witt_approximation_core.composite_expr_plus_2linear, witt_approximation_core.offset_q_plus_four, witt_approximation_core.linear_expr_3q_plus_16]
  ring

theorem upper_and_lower_bound (d : ℕ) {q : ℕ} (t : ℕ) (hq : 3 ≤ q) :
    q_t_bound q t ≤ sum_d_q_helper d q t ∧ 20 ≤ sum_d_q_helper d q t := by
  have hl := closed_form_polynomial_and_sum_bounds q t
  have h1 : 6 * q * (t + 1) ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
    nlinarith [Nat.zero_le t, Nat.zero_le q]
  have h2 : 6 * 1 * 4 * 62 ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) (by omega)
  simp only [q_t_bound, sum_d_q_helper, hl]
  omega

end polynomial_and_sum_bounds

theorem fourth_power_bound_proof : polynomial_and_sum_bounds := by
  intro d q t hq hm
  obtain ⟨hr, hy⟩ := polynomial_and_sum_bounds.upper_and_lower_bound d t hq
  set y := sum_d_q_helper d q t with h_y_def_2
  have hd : d ≤ y := by simp only [h_y_def_2, sum_d_q_helper]; omega
  have hm' : iterated_function_qt q t ≤ 2 ^ (y + 5) := by
    rw [pow_succ] at hm
    omega
  have shifted_poly_eq := polynomial_and_sum_bounds.polynomial_le_two_pow_polynomial_and_sum_bounds hy
  have hsq : q_t_bound q t ^ 2 + 10 ≤ y ^ 2 + 10 := by
    have := Nat.pow_le_pow_left hr 2
    omega
  have H_product_rule : (q_t_bound q t ^ 2 + 10) * (d + 1) ≤ (y ^ 2 + 10) * (y + 1) :=
    Nat.mul_le_mul hsq (by omega)
  have h_degree_cond : pairing_index_formula d q t ≤ 2 ^ (y + 6) := by
    have h5 : 2 ^ (y + 5) = 2 ^ y * 32 := by rw [pow_add]; norm_num
    have reduction_coordinate_height_dichotomy : 2 ^ (y + 6) = 2 ^ y * 64 := by rw [pow_add]; norm_num
    simp only [pairing_index_formula]
    omega
  calc pairing_index_formula d q t ^ 4 ≤ (2 ^ (y + 6)) ^ 4 := Nat.pow_le_pow_left h_degree_cond 4
    _ = 2 ^ (4 * y + 24) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ (4 * y + 40) := Nat.pow_le_pow_right (by norm_num) (by omega)

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
