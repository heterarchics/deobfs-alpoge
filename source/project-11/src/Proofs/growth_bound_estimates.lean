import Proofs.height_data_and_rules

namespace multivariate_polynomial_homogeneous.tower_double_exp_bound
open bounded_height_framework

theorem bound_from_shifted_time {a τ t e R J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (ha : a ≤ τ * J)
    (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J :=
  ha.trans (mul_le_mul_of_nonneg_right (by linarith) left_kernel_of_one_minus_eps)

theorem bound_at_unit_time {a t R J : ℝ} (ht : t = 1) (left_kernel_of_one_minus_eps : 0 ≤ J) (ha : a ≤ J / 4)
    (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 left_kernel_of_one_minus_eps]

theorem doubled_bound_at_unit_time {a t R J : ℝ} (ht : t = 1) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 left_kernel_of_one_minus_eps]

theorem floor_function_bound {Q J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) : Q * bounded_height_framework.negation_vector 0 ≤ J := by
  rwa [show bounded_height_framework.negation_vector 0 = 0 by simp [bounded_height_framework.negation_vector], mul_zero]

theorem bound_qa_le_j_recursive_bound_estimates {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R)
    (he : e ≤ 1 / 12) (hR : 0 < R) (left_kernel_of_one_minus_eps : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (ha.trans h1) hQ]

theorem bound_qa_le_j_extended {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L)
    (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (left_kernel_of_one_minus_eps : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h_r_nonneg : 0 < R := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := by nlinarith
  have h_q_pos : 0 < Q' := by nlinarith
  have h1 : Q * (J / Q') ≤ J / R := by
    rw [mul_div_assoc', div_le_div_iff₀ h_q_pos h_r_nonneg]
    nlinarith [mul_le_mul_of_nonneg_left hQ' j_squared_eq_neg_one]
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left j_squared_eq_neg_one (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hQ, mul_le_mul_of_nonneg_left ha hQ]

theorem log_bound_for_integral_element (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    bounded_height_framework.negation_vector (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have term_vldmqn : (a : ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1 : ℝ) ≤ ((B : ℝ) + 2) * (k + 1) := by
    nlinarith [(B.cast_nonneg : (0 : ℝ) ≤ B), (k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B : ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg a.cast_nonneg]
    nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h2 : bounded_height_framework.negation_vector (a : ℤ) ≤ Real.log (((B : ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (one_pos.trans_le (le_max_left _ _)) hmax
  nlinarith [Real.log_nonneg h1, (k.cast_nonneg : (0 : ℝ) ≤ k)]

end multivariate_polynomial_homogeneous.tower_double_exp_bound
