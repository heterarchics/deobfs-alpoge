module
public import Proofs.weighted_prime_exception_bound

@[expose] public section

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.polynomial_diophantine_constraints

theorem diophantine_inequality_bound {c n k : ℕ} {T G σ' hi combined_structural_conditions_analytic_coordinate_subalgebra η δ₁ Λ Y p : ℝ} (hc : 6 ≤ c) (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G)
    (hσ : 1 ≤ σ') (hn : (n : ℝ) ≤ T) (hk : (k : ℝ) ≤ T) (h_ratio_nonneg : 0 ≤ hi) (hhi : 4 * hi ≤ k * σ')
    (h_combined_conditions : combined_structural_conditions_analytic_coordinate_subalgebra ≤ 10 * (σ' + hi) * T) (hη : η ≤ 5 * (σ' + hi)) (hδ₁ : δ₁ ≤ 1)
    (hΛ : (σ' * G * T) ^ c ≤ Λ) (lambda_le_y : Λ ≤ Y ^ 2) (log_height_nonneg : 0 ≤ Y) (hY : Y ≤ 2 * p) :
    16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ p ∧ 8 * √(n : ℝ) * ((k + 1) * (combined_structural_conditions_analytic_coordinate_subalgebra + η + (σ' + hi) * δ₁)) ≤ p := by
  have valuation_subring_integral : (0 : ℝ) ≤ T := by linarith
  have h_sigma_exists : (0 : ℝ) ≤ σ' := by linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have transition_matrix_existence : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs1 : σ' * T ^ 2 ≤ σ' * G * T := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_ideal_gen_prop valuation_subring_integral) h_sigma_exists
    nlinarith [h]
  have hA1 : 1 ≤ σ' * T ^ 2 := by nlinarith
  have h_dual_pair : (σ' * T ^ 2) ^ 6 ≤ Λ := by
    calc (σ' * T ^ 2) ^ 6 ≤ (σ' * G * T) ^ 6 := pow_le_pow_left₀ (by linarith) hs1 6
      _ ≤ (σ' * G * T) ^ c := pow_le_pow_right₀ (by linarith) hc
      _ ≤ Λ := hΛ
  have h_pow_le_pow_three : (σ' * T ^ 2) ^ 3 ≤ Y := by
    by_contra hlt
    push_neg at hlt
    have h_poly_coeff_nonneg : 0 ≤ (σ' * T ^ 2) ^ 3 := by positivity
    have h2 : Y ^ 2 < ((σ' * T ^ 2) ^ 3) ^ 2 := by nlinarith
    have h3 : ((σ' * T ^ 2) ^ 3) ^ 2 = (σ' * T ^ 2) ^ 6 := by ring
    linarith
  have hp : (σ' * T ^ 2) ^ 3 / 2 ≤ p := by linarith
  have coeff_map_2 : (σ' * T ^ 2) ^ 3 = σ' ^ 3 * T ^ 6 := by ring
  have hσ2 : 1 ≤ σ' ^ 2 := by nlinarith
  have sigma_cube_fixes : σ' ≤ σ' ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hσ2 h_sigma_exists
    have e : σ' * σ' ^ 2 = σ' ^ 3 := by ring
    linarith
  have valuation_power_ratio_2 : σ' * T ^ 6 ≤ σ' ^ 3 * T ^ 6 := mul_le_mul_of_nonneg_right sigma_cube_fixes (by positivity)
  have iterated_tower_bounds_2 : 100 * T ≤ T ^ 2 := by nlinarith
  have not_in_iterated_tower : (100 : ℝ) ≤ T ^ 2 := by nlinarith
  have pow_le_pow_11 : σ' * T ^ 4 * 100 ≤ σ' * T ^ 4 * T ^ 2 := mul_le_mul_of_nonneg_left not_in_iterated_tower (by positivity)
  have h_power_eq_4 : σ' * T ^ 4 * T ^ 2 = σ' * T ^ 6 := by ring
  have h_det_norm_lower_bound : 50 * (σ' * T ^ 4) ≤ (σ' * T ^ 2) ^ 3 / 2 := by linarith
  have h_card_bound_25 : (k : ℝ) * σ' ≤ T * σ' := mul_le_mul_of_nonneg_right hk h_sigma_exists
  have h_hi_le_g_beta_t_sq : hi ≤ T * σ' / 4 := by linarith
  refine ⟨?_, ?_⟩
  · have hn2 : (n : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ quadratic_form_real_part_nonnegativity hn 2
    have e1 : (n : ℝ) ^ 2 * ((k : ℝ) + 2) ≤ T ^ 2 * (T + 2) :=
      mul_le_mul hn2 (by linarith) (by positivity) (by positivity)
    have e2 : (n : ℝ) ^ 2 * ((k : ℝ) + 2) * hi ≤ T ^ 2 * (T + 2) * (T * σ' / 4) :=
      mul_le_mul e1 h_hi_le_g_beta_t_sq h_ratio_nonneg (by positivity)
    have eval_rename_sum_inr_eq_aeval_map : σ' * T ^ 3 * 2 ≤ σ' * T ^ 3 * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have bounded_rational_projection_from_linear_map : σ' * T ^ 3 * T = σ' * T ^ 4 := by ring
    have bounded_height_and_index_main_implication : T ^ 2 * (T + 2) * (T * σ' / 4) = (σ' * T ^ 3 * T + σ' * T ^ 3 * 2) / 4 := by ring
    have nonzero_weight_existence_main_implication_chains_2 : 16 * (n : ℝ) ^ 2 * (k + 2) * hi = 16 * ((n : ℝ) ^ 2 * ((k : ℝ) + 2) * hi) := by ring
    rw [nonzero_weight_existence_main_implication_chains_2]
    linarith
  · have hX1 : (σ' + hi) * δ₁ ≤ (σ' + hi) * 1 := mul_le_mul_of_nonneg_left hδ₁ (by linarith)
    have h_norm_le_t : hi * T ≤ T * σ' / 4 * T := mul_le_mul_of_nonneg_right h_hi_le_g_beta_t_sq valuation_subring_integral
    have hX2 : σ' * T * 100 ≤ σ' * T * T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h_x_cubed_le : σ' * 100 ≤ σ' * T := mul_le_mul_of_nonneg_left hT h_sigma_exists
    have h_combined_bound_3 : combined_structural_conditions_analytic_coordinate_subalgebra ≤ 10 * σ' * T + 10 * (hi * T) := by nlinarith [h_combined_conditions]
    have hX : combined_structural_conditions_analytic_coordinate_subalgebra + η + (σ' + hi) * δ₁ ≤ 3 * (σ' * T ^ 2) := by nlinarith
    have hsq : √(n : ℝ) ≤ T := by
      have h1 : (n : ℝ) ≤ T ^ 2 := by nlinarith
      calc √(n : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt h1
        _ = T := Real.sqrt_sq valuation_subring_integral
    have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    have hc1 : 8 * √(n : ℝ) * ((k : ℝ) + 1) ≤ 8 * T * (2 * T) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    calc 8 * √(n : ℝ) * ((k + 1) * (combined_structural_conditions_analytic_coordinate_subalgebra + η + (σ' + hi) * δ₁))
        = (8 * √(n : ℝ) * ((k : ℝ) + 1)) * (combined_structural_conditions_analytic_coordinate_subalgebra + η + (σ' + hi) * δ₁) := by ring
      _ ≤ (8 * √(n : ℝ) * ((k : ℝ) + 1)) * (3 * (σ' * T ^ 2)) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ (8 * T * (2 * T)) * (3 * (σ' * T ^ 2)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = 48 * (σ' * T ^ 4) := by ring
      _ ≤ (σ' * T ^ 2) ^ 3 / 2 := by
        have h0 : 0 ≤ σ' * T ^ 4 := by positivity
        linarith
      _ ≤ p := hp

end spectral_character_approximation.global_zeta_properties.polynomial_diophantine_constraints
