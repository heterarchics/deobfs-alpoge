import Proofs.ackermann_growth_bounds_7

namespace bounded_height_framework_2.gaussian_theta_transformations

open height_discriminant_degree_bounds

private lemma rational_bound_by_power_of_two (g E : ℕ) (c D : ℝ) (hc : 1 / (2 : ℝ) ^ E ≤ c)
    (hD : D ≤ 3 ^ g) :
    (6 * g + 4) / c ^ 2 + (6 * D + 1) / c ^ 4 ≤
      (((6 * g + 4) * (2 ^ E) ^ 2 + (6 * 3 ^ g + 1) * (2 ^ E) ^ 4 : ℕ) : ℝ) := by
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have ht : 1 / c ≤ 2 ^ E := by
    rw [one_div_le hc0 (by positivity)]
    exact hc
  have height_of_finite_family_nonneg : 0 ≤ 1 / c := by positivity
  have h2 : (1 / c) ^ 2 ≤ ((2 : ℝ) ^ E) ^ 2 := pow_le_pow_left₀ height_of_finite_family_nonneg ht 2
  have h4 : (1 / c) ^ 4 ≤ ((2 : ℝ) ^ E) ^ 4 := pow_le_pow_left₀ height_of_finite_family_nonneg ht 4
  have hD' : 6 * D + 1 ≤ 6 * (3 : ℝ) ^ g + 1 := by linarith
  rw [div_eq_mul_one_div (6 * (g : ℝ) + 4), div_eq_mul_one_div (6 * D + 1), ← one_div_pow,
    ← one_div_pow]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
    (mul_le_mul hD' h4 (by positivity) (by positivity))

private lemma exponential_polynomial_bound_gaussian_theta_transformations (g : ℕ) :
    (6 * g + 4) * (2 ^ (2 * g * g + g + 1)) ^ 2 +
        (6 * 3 ^ g + 1) * (2 ^ (2 * g * g + g + 1)) ^ 4 + 1 ≤
      2 ^ (8 * g * g + 6 * g + 8) := by
  set P := 2 ^ (2 * g * g + g + 1) with hP
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have h_p_sq_le_p_four : P ^ 2 ≤ P ^ 4 := Nat.pow_le_pow_right hP1 (by norm_num)
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  have h2g : 2 ^ g ≤ 2 ^ (2 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3g : 3 ^ g ≤ 2 ^ (2 * g) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) g
  have hQ : 1 ≤ 2 ^ (2 * g) * P ^ 4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have H_product_rule : 2 ^ (8 * g * g + 6 * g + 8) = 16 * (2 ^ (2 * g) * P ^ 4) := by
    rw [hP]
    ring
  rw [H_product_rule]
  have e1 : (6 * g + 4) * P ^ 2 ≤ (8 * 2 ^ (2 * g)) * P ^ 4 :=
    Nat.mul_le_mul (by omega) h_p_sq_le_p_four
  have e2 : (6 * 3 ^ g + 1) * P ^ 4 ≤ (7 * 2 ^ (2 * g)) * P ^ 4 :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

private lemma linear_bound_by_power_of_two_gaussian_theta_transformations (g : ℕ) : 4 * g + 4 ≤ 2 ^ (g + 2) := by
  induction g with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma quadratic_le_two_pow_plus_four (g : ℕ) : 8 * g * g + 6 * g + 8 ≤ 2 ^ (4 * g + 4) := by
  induction g with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (4 * (n + 1) + 4) = 16 * 2 ^ (4 * n + 4) := by ring
    rw [h]
    nlinarith

private lemma g_prime_lower_bound (g : ℕ) : 8 * g * g + 6 * g + 8 ≤ 2 ^ 2 ^ (g + 2) :=
  (quadratic_le_two_pow_plus_four g).trans
    (Nat.pow_le_pow_right (by norm_num) (linear_bound_by_power_of_two_gaussian_theta_transformations g))

theorem instance_gaussian_theta_transformations_2 : first_bound_implies_ackermann_le := by
  intro h_intro_106 h_intro_var_14 h_g_2 g
  have hceil : ⌈(6 * (g : ℝ) + 4) / capped_threshold_value g ^ 2 +
      (6 * gaussian_theta_lattice_bound.gaussian_sum_over_integer_lattice g + 1) / capped_threshold_value g ^ 4⌉₊ ≤
      (6 * g + 4) * (2 ^ (2 * g * g + g + 1)) ^ 2 +
        (6 * 3 ^ g + 1) * (2 ^ (2 * g * g + g + 1)) ^ 4 :=
    Nat.ceil_le.mpr (rational_bound_by_power_of_two g _ _ _ (h_g_2 g) (h_intro_var_14 g))
  have h_fiber_product : 2 ^ (8 * g * g + 6 * g + 8) ≤ 2 ^ 2 ^ 2 ^ (g + 2) :=
    Nat.pow_le_pow_right (by norm_num) (g_prime_lower_bound g)
  unfold ceiling_function_nat gaussian_theta_lattice_bound.sum_abs_finset shifted_ackermann
  calc _ ≤ (6 * g + 4) * (2 ^ (2 * g * g + g + 1)) ^ 2 +
        (6 * 3 ^ g + 1) * (2 ^ (2 * g * g + g + 1)) ^ 4 + 1 := by omega
    _ ≤ 2 ^ (8 * g * g + 6 * g + 8) := exponential_polynomial_bound_gaussian_theta_transformations g
    _ ≤ 2 ^ 2 ^ 2 ^ (g + 2) := h_fiber_product
    _ ≤ ack 4 (g + 5) := h_intro_106 g

end bounded_height_framework_2.gaussian_theta_transformations

