module
public import Proofs.extended_index_valuation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure.field_asymptotic_error_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem asymptotic_error_bounds_2 {T T₂ e₁ e₂ G₁ G₂ supported_by_K_only : ℝ} {c₂ d N : ℕ} (hT : 100 ≤ T) (hT₂ : T₂ = T ^ 30)
    (he₁ : e₁ = (T₂ ^ (c₂ + 10))⁻¹) (he₂ : e₂ = (T₂ ^ c₂)⁻¹) (h_e2_bound : e₂ ≤ 1 / T₂) (hN : (N : ℝ) ≤ T ^ 5)
    (hd : (d : ℝ) ≤ T) (supported_by_k_3 : supported_by_K_only ^ 10 ≤ T) (hG₁ : 0 ≤ G₁) (hG : T₂ ^ 3 * G₁ ≤ G₂) :
    (N : ℝ) * e₁ + e₂ / 2 ≤ 1 / 10 ∧ 3600 * (N : ℝ) * e₁ ≤ e₂ ∧ (N : ℝ) ≤ Real.exp T₂ ∧
      (50 * supported_by_K_only * (N : ℝ) ^ 2 * T₂) ^ 2 * G₁ ≤ G₂ ∧ (T₂ ^ 5)⁻¹ ≤ 1 ∧
      1000 * (d : ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ (T₂ ^ 5)⁻¹ ∧ supported_by_K_only ≤ T₂ := by
  have analytic_approx_3 : (1:ℝ) ≤ T := by linarith
  have h_t2_ge_one : (1:ℝ) ≤ T₂ := by rw [hT₂]; exact one_le_pow₀ analytic_approx_3
  have h_t2_pos : (0:ℝ) < T₂ := by linarith
  have interval_bound_2 : T ^ 23 ≤ T₂ := by rw [hT₂]; exact pow_le_pow_right₀ analytic_approx_3 (by norm_num)
  have field_descent_to_polynomial : T ^ 5 ≤ T ^ 23 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
  have iterated_tower_bounds_3 : T ^ 2 ≤ T ^ 23 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
  have cumulative_implication_4 : T ^ 4 ≤ T ^ 23 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
  have pow_le_self_2 : (10000:ℝ) ≤ T ^ 2 := by nlinarith
  have h_t2_lower_bound : (10000:ℝ) ≤ T₂ := by linarith
  have valuation_bound_submodule_2 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have moller_character_formula : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have h_meet_step : (N:ℝ) ≤ T₂ := hN.trans (field_descent_to_polynomial.trans interval_bound_2)
  have h_height_degree_bounds : 0 ≤ e₂ := by rw [he₂]; positivity
  have h_e1_nonneg : 0 ≤ e₁ := by rw [he₁]; positivity
  have h_val_subring_ne_zero : (0:ℝ) < T₂ ^ 10 := by positivity
  have e1_eq_max : e₁ = e₂ * (T₂ ^ 10)⁻¹ := by rw [he₁, he₂, pow_add, mul_inv]
  have h_pow_le_pow_32 : T₂ ^ 2 ≤ T₂ ^ 10 := pow_le_pow_right₀ h_t2_ge_one (by norm_num)
  have cross_product_proportionality : 3600 * (N:ℝ) ≤ T₂ ^ 10 := by
    have h1 : 3600 * (N:ℝ) ≤ T₂ * T₂ := mul_le_mul (by linarith) h_meet_step valuation_bound_submodule_2 h_t2_pos.le
    have h2 : T₂ * T₂ = T₂ ^ 2 := by ring
    linarith
  have g2 : 3600 * (N:ℝ) * e₁ ≤ e₂ := by
    have h := (div_le_one h_val_subring_ne_zero).2 cross_product_proportionality
    calc 3600 * (N:ℝ) * e₁ = (3600 * (N:ℝ) / T₂ ^ 10) * e₂ := by rw [e1_eq_max]; ring
      _ ≤ 1 * e₂ := mul_le_mul_of_nonneg_right h h_height_degree_bounds
      _ = e₂ := one_mul _
  have e_two_bound : e₂ ≤ 1 / 100 := h_e2_bound.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hNe : 0 ≤ (N:ℝ) * e₁ := mul_nonneg valuation_bound_submodule_2 h_e1_nonneg
  have h_mul_le_mul_20 : 3600 * ((N:ℝ) * e₁) ≤ e₂ := by rw [← mul_assoc]; exact g2
  have weight_sq_le_t : supported_by_K_only ^ 2 ≤ T := by
    rcases le_total (supported_by_K_only ^ 2) 1 with h | h
    · linarith
    · calc supported_by_K_only ^ 2 ≤ (supported_by_K_only ^ 2) ^ 5 := le_self_pow₀ h (by norm_num)
        _ = supported_by_K_only ^ 10 := by ring
        _ ≤ T := supported_by_k_3
  have ideal_power_membership : (N:ℝ) ^ 4 ≤ (T ^ 5) ^ 4 := pow_le_pow_left₀ valuation_bound_submodule_2 hN 4
  have h_det_norm_lower_bound : 2500 * supported_by_K_only ^ 2 * (N:ℝ) ^ 4 ≤ T₂ := by
    have h1 : 2500 * supported_by_K_only ^ 2 ≤ T ^ 2 * T := mul_le_mul (by linarith) weight_sq_le_t (sq_nonneg _) (by positivity)
    have h2 : 2500 * supported_by_K_only ^ 2 * (N:ℝ) ^ 4 ≤ T ^ 2 * T * (T ^ 5) ^ 4 :=
      mul_le_mul h1 ideal_power_membership (by positivity) (by positivity)
    have h3 : T ^ 2 * T * (T ^ 5) ^ 4 = T ^ 23 := by ring
    linarith
  have modular_difference_expression_derivative : (d:ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ moller_character_formula hd 2
  have h_finrank_bound_6 : 1000 * (d:ℝ) ^ 2 ≤ T₂ ^ 3 := by
    have h1 : 1000 * (d:ℝ) ^ 2 ≤ T ^ 2 * T ^ 2 := mul_le_mul (by linarith) modular_difference_expression_derivative (by positivity) (by positivity)
    have h2 : T ^ 2 * T ^ 2 = T ^ 4 := by ring
    have h3 : T₂ ≤ T₂ ^ 3 := by
      calc T₂ = T₂ ^ 1 := (pow_one _).symm
        _ ≤ T₂ ^ 3 := pow_le_pow_right₀ h_t2_ge_one (by norm_num)
    linarith
  have h_e1_le_t2_inv : e₁ ≤ (T₂ ^ 10)⁻¹ := by
    rw [he₁]; exact inv_anti₀ h_val_subring_ne_zero (pow_le_pow_right₀ h_t2_ge_one (by omega))
  refine ⟨by linarith, g2, by linarith [Real.add_one_le_exp T₂], ?_, ?_, ?_, ?_⟩
  · calc (50 * supported_by_K_only * (N:ℝ) ^ 2 * T₂) ^ 2 * G₁ = (2500 * supported_by_K_only ^ 2 * (N:ℝ) ^ 4) * (T₂ ^ 2 * G₁) := by ring
      _ ≤ T₂ * (T₂ ^ 2 * G₁) := mul_le_mul_of_nonneg_right h_det_norm_lower_bound (by positivity)
      _ = T₂ ^ 3 * G₁ := by ring
      _ ≤ G₂ := hG
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ h_t2_ge_one)
  · have step : 1000 * (d:ℝ) ^ 2 * e₁ ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ :=
      mul_le_mul h_finrank_bound_6 h_e1_le_t2_inv h_e1_nonneg (by positivity)
    have heq : T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 = (T₂ ^ 5)⁻¹ := by
      field_simp
    calc 1000 * (d:ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 :=
          mul_le_mul_of_nonneg_right step (by positivity)
      _ = (T₂ ^ 5)⁻¹ := heq
  · rcases le_total supported_by_K_only 1 with h | h
    · linarith
    · nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure.field_asymptotic_error_estimates
