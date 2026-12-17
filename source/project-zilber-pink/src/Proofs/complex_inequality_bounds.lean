module

public import Mathlib

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

theorem complex_inequality_bound_additive_combinatorics_sieve_2 {β T matrix_entrywise_analytic_analytic_matrix_implicit_function poly_bounded_at e e₁ R₀ Ord : ℝ} {k q : ℕ} (hT : 100 ≤ T) (hβ : T ^ 200 ≤ β) (b_le_approximation : poly_bounded_at ≤ β * T ^ 2)
    (h_approx_nonneg : 0 ≤ poly_bounded_at) (submatrix_from_rows : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * e) (h_bound_product_2 : matrix_entrywise_analytic_analytic_matrix_implicit_function * e ≤ β / T ^ 10) (he₁ : 0 ≤ e₁) (e1_eq_max : e₁ ≤ β / T ^ 10)
    (hk : T ^ 60 ≤ k) (hq : β / T ^ 10 ≤ q) (hq' : (q : ℝ) ≤ β / T ^ 10 + 1) (hR₀ : 0 ≤ R₀)
    (h_r0_upper_bound : R₀ ≤ 3 * β * T ^ 6) (witness_exists_2 : 0 ≤ Ord) (ord_upper_bound : Ord ≤ β ^ 2 * T ^ 40) :
    2 * (3 * (e₁ + matrix_entrywise_analytic_analytic_matrix_implicit_function * e) + 2 * poly_bounded_at * T ^ 2 / k + 10) +
        √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ β / T := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx_3 : 1 ≤ T := by linarith
  have hP : 0 < T ^ 10 := by positivity
  obtain ⟨B, b_def⟩ : ∃ B : ℝ, B = β / T ^ 10 := ⟨_, rfl⟩
  rw [← b_def] at h_bound_product_2 e1_eq_max hq hq'
  have beta_eq_sum : β = B * T ^ 10 := by rw [b_def, div_mul_cancel₀ _ hP.ne']
  clear b_def
  subst beta_eq_sum
  have pow_le_bound : T ^ 190 ≤ B := by
    have h : T ^ 190 * T ^ 10 ≤ B * T ^ 10 := by rw [← pow_add]; exact hβ
    exact le_of_mul_le_mul_right h hP
  have hB : 100 ≤ B := le_trans hT (le_trans (le_self_pow₀ analytic_approx_3 (by norm_num)) pow_le_bound)
  have hB0 : 0 < B := by linarith
  have transition_matrix_existence : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have zero_character_bounded_denominator : (0 : ℝ) < q := by linarith
  have q_in_weight_submodule : (0 : ℝ) < q * k := mul_pos zero_character_bounded_denominator transition_matrix_existence
  have hE : e₁ + matrix_entrywise_analytic_analytic_matrix_implicit_function * e ≤ 2 * B := by linarith
  have h_approx_bound_14 : poly_bounded_at * T ^ 2 / k ≤ B := by
    rw [div_le_iff₀ transition_matrix_existence]
    calc poly_bounded_at * T ^ 2 ≤ (B * T ^ 10 * T ^ 2) * T ^ 2 := mul_le_mul_of_nonneg_right b_le_approximation (by positivity)
      _ = B * T ^ 14 := by ring
      _ ≤ B * T ^ 60 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx_3 (by norm_num)) hB0.le
      _ ≤ B * k := mul_le_mul_of_nonneg_left hk hB0.le
  have rationals_in_subring : Ord / (q * k) ≤ B := by
    rw [div_le_iff₀ q_in_weight_submodule]
    calc Ord ≤ (B * T ^ 10) ^ 2 * T ^ 40 := ord_upper_bound
      _ = B * (B * T ^ 60) := by ring
      _ ≤ B * (q * k) := mul_le_mul_of_nonneg_left (mul_le_mul hq hk (by positivity) zero_character_bounded_denominator.le) hB0.le
  have hR : R₀ ≤ 3 * (B * T ^ 16) := by
    calc R₀ ≤ 3 * (B * T ^ 10) * T ^ 6 := h_r0_upper_bound
      _ = 3 * (B * T ^ 16) := by ring
  have spectrum_map_comp_3 : 1 ≤ B * T ^ 16 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ analytic_approx_3)
  have norm_inv_two_rat_le_one : (q : ℝ) ≤ 2 * B := by linarith
  have t1 : (q : ℝ) * R₀ ≤ (2 * B) * (3 * (B * T ^ 16)) := mul_le_mul norm_inv_two_rat_le_one hR hR₀ (by linarith)
  have t2 : (R₀ + 1) * Ord / (q * k) ≤ (4 * (B * T ^ 16)) * B := by
    rw [mul_div_assoc]
    exact mul_le_mul (by linarith) rationals_in_subring (div_nonneg witness_exists_2 q_in_weight_submodule.le) (by linarith)
  have sum_bounded_by_next_growth : 20 * (R₀ + 1) ≤ B * (B * T ^ 16) := by
    have h80 := mul_le_mul_of_nonneg_right (show (80 : ℝ) ≤ B by linarith)
      (show 0 ≤ B * T ^ 16 by positivity)
    linarith
  have hsq : (17 * (B * T ^ 8)) ^ 2 = 289 * (B * (B * T ^ 16)) := by ring
  have h_lin_form_bound : 0 ≤ B * (B * T ^ 16) := by positivity
  have opaque_X_property_from_group_data : 4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1)) ≤ (17 * (B * T ^ 8)) ^ 2 := by
    have e1 : 8 * (q : ℝ) * R₀ = 8 * (q * R₀) := by ring
    have e2 : 4 * (R₀ + 1) * Ord / (q * k) = 4 * ((R₀ + 1) * Ord / (q * k)) := by ring
    have g_inverse_lipschitz : (2 * B) * (3 * (B * T ^ 16)) = 6 * (B * (B * T ^ 16)) := by ring
    have eventually_property_c_at_top : (4 * (B * T ^ 16)) * B = 4 * (B * (B * T ^ 16)) := by ring
    rw [hsq, e1, e2]
    linarith
  have hS : √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ 17 * (B * T ^ 8) :=
    (Real.sqrt_le_left (by positivity)).mpr opaque_X_property_from_group_data
  have hr : B * T ^ 10 / T = B * T ^ 9 := by
    rw [div_eq_iff valuation_subring_integral.ne']
    ring
  have z_sub_x_ne_zero : B ≤ B * T ^ 8 := le_mul_of_one_le_right hB0.le (one_le_pow₀ analytic_approx_3)
  have h_sub_ne_zero : 100 * (B * T ^ 8) ≤ B * T ^ 9 := by
    calc 100 * (B * T ^ 8) ≤ T * (B * T ^ 8) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = B * T ^ 9 := by ring
  have bounded_height_and_index_main_implication : 2 * poly_bounded_at * T ^ 2 / k = 2 * (poly_bounded_at * T ^ 2 / k) := by ring
  rw [hr, bounded_height_and_index_main_implication]
  linarith

theorem rho_err_product_bound {β T ρ err : ℝ} (hT : 100 ≤ T) (hρ : 0 ≤ ρ) (h_one_le_rho_2 : ρ ≤ T) (h_sum_bound_4 : 0 ≤ err)
    (h_sum_bound_14 : err ≤ β ^ 2 * T ^ 30) :
    (1 + 1 / (1 / T)) * (5 * (1 + ρ) * err) ≤ β ^ 2 * T ^ 40 := by
  have analytic_approx_3 : 1 ≤ T := by linarith
  rw [one_div_one_div]
  have h1 : 5 * (1 + ρ) * err ≤ 5 * (1 + T) * (β ^ 2 * T ^ 30) :=
    mul_le_mul (by linarith) h_sum_bound_14 h_sum_bound_4 (by linarith)
  have h2 : (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have cast_expansion_eq : 100 ≤ T ^ 8 := le_trans hT (le_self_pow₀ analytic_approx_3 (by norm_num))
  have h3 : 5 * (1 + T) * (1 + T) ≤ T ^ 10 := by
    have lam_ge_hundred : T ^ 2 * 100 ≤ T ^ 2 * T ^ 8 := mul_le_mul_of_nonneg_left cast_expansion_eq (by positivity)
    have eval_sum_result : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    rw [eval_sum_result]
    nlinarith
  calc (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) := h2
    _ = (5 * (1 + T) * (1 + T)) * (β ^ 2 * T ^ 30) := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

end additive_combinatorics_sieve
