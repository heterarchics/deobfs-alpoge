module
public import Proofs.log_theta_power_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression.polynomial_theta_error_bounds

theorem analytic_inequality_bound_polynomial_theta_error_bounds {N L n q z ε o h_lattice_le_t : ℝ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hn : 2 ≤ n) (hnq : n ≤ q) (norm_nonneg_z : 0 ≤ z)
    (hz : z ≤ q) (hε0 : 0 ≤ ε) (hε : ε ≤ 2) (h_o_nonneg : 0 ≤ o) (ho : o ≤ 1) (h_u_exists : 1000 ≤ h_lattice_le_t)
    (hnn : 10 ^ 5 * q * h_lattice_le_t ^ 2 ≤ n ^ 2) :
    10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * h_lattice_le_t +
        100 * Real.sqrt (N * L * z) * h_lattice_le_t ≤ n * Real.sqrt (N * L) := by
  have l_pos : (0 : ℝ) ≤ L := by linarith
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := by linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by linarith
  have h_lt_ne_zero : (0 : ℝ) ≤ h_lattice_le_t := by linarith
  have imaginary_part_inequality : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  have hb1 : (1 : ℝ) ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  rw [Real.sqrt_mul l_pos (n + 1), Real.sqrt_mul (mul_nonneg valuation_bound_submodule_2 l_pos) z, Real.sqrt_mul valuation_bound_submodule_2 L]
  set a := Real.sqrt N
  set b := Real.sqrt L
  set s := Real.sqrt (n + 1)
  set t := Real.sqrt z
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have height_of_finite_family_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have hu0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by linarith)
  have htu : t ≤ Real.sqrt q := Real.sqrt_le_sqrt hz
  have h_n_le_q : 10 ^ 5 * n * h_lattice_le_t ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg h_lattice_le_t]
  have hlq : 10 ^ 5 * h_lattice_le_t ^ 2 ≤ n := by nlinarith
  have hl : h_lattice_le_t ≤ n / 10 ^ 8 := by nlinarith
  have hu : Real.sqrt q * h_lattice_le_t ≤ n / 316 := by
    have h1 : (Real.sqrt q * h_lattice_le_t) ^ 2 ≤ (n / 316) ^ 2 := by
      rw [mul_pow, hu2]
      nlinarith
    nlinarith [mul_nonneg hu0 h_lt_ne_zero]
  have hs : s * h_lattice_le_t ≤ n / 200 := by
    have h1 : (s * h_lattice_le_t) ^ 2 ≤ (n / 200) ^ 2 := by
      rw [mul_pow, pfaffian_as_determinant_of_submatrix]
      nlinarith [sq_nonneg h_lattice_le_t]
    nlinarith [mul_nonneg hs0 h_lt_ne_zero]
  have ht : t * h_lattice_le_t ≤ Real.sqrt q * h_lattice_le_t := mul_le_mul_of_nonneg_right htu h_lt_ne_zero
  have inner : 40 * h_lattice_le_t + 10 * (s * h_lattice_le_t) + 100 * (t * h_lattice_le_t) ≤ n := by linarith
  have corollary_Q : 0 ≤ b := by linarith
  have e1 : ε * b * h_lattice_le_t ≤ 2 * b * h_lattice_le_t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε corollary_Q) h_lt_ne_zero
  have e2 : (o + 1) * h_lattice_le_t ≤ 2 * b * h_lattice_le_t :=
    mul_le_mul_of_nonneg_right (by linarith) h_lt_ne_zero
  have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left inner corollary_Q
  have sum_eq_2 : 10 * (ε * b + b * s + o + 1) * h_lattice_le_t + 100 * (b * t) * h_lattice_le_t ≤ n * b := by nlinarith
  calc 10 * a * (ε * b + b * s + o + 1) * h_lattice_le_t + 100 * (a * b * t) * h_lattice_le_t
      = a * (10 * (ε * b + b * s + o + 1) * h_lattice_le_t + 100 * (b * t) * h_lattice_le_t) := by ring
    _ ≤ a * (n * b) := mul_le_mul_of_nonneg_left sum_eq_2 (by linarith)
    _ = n * (a * b) := by ring

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression.polynomial_theta_error_bounds
