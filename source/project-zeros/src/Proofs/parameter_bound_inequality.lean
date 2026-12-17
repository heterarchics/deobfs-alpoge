module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.parameter_bound_existence

theorem exists_K_with_bound {ε A S Λ τ : ℝ} (hε : ε ≤ 1 / 2) (hΛ : 0 < Λ) (hτ : 0 ≤ τ)
    (h_det_norm_lower_bound : 8 * S * (4 * |A| + 4) ≤ τ ^ 2 * Λ) :
    ∃ K : ℝ, 0 < K ∧ ε + A / (K * Λ) < 1 ∧ √(8 * S * K) ≤ τ := by
  have hM : 0 < 4 * |A| + 4 := by positivity
  refine ⟨(4 * |A| + 4) / Λ, div_pos hM hΛ, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hΛ.ne']
    have h1 : A / (4 * |A| + 4) ≤ |A| / (4 * |A| + 4) :=
      div_le_div_of_nonneg_right (le_abs_self A) hM.le
    have h2 : |A| / (4 * |A| + 4) < 1 / 2 := by
      rw [div_lt_iff₀ hM]; nlinarith [abs_nonneg A]
    linarith
  · have h3 : 8 * S * ((4 * |A| + 4) / Λ) ≤ τ ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hΛ]; exact h_det_norm_lower_bound
    calc √(8 * S * ((4 * |A| + 4) / Λ)) ≤ √(τ ^ 2) := Real.sqrt_le_sqrt h3
      _ = τ := Real.sqrt_sq hτ

theorem main_inequality_estimate_parameter_bound_existence {T G σ' total_rank_sum theta_automorphic_forms Λ t S : ℝ} {c c₂ : ℕ} (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (hσ : 1 ≤ σ')
    (h_uniform_finrank : 1 ≤ total_rank_sum) (h_matrix_eq : total_rank_sum ≤ 2 * (σ' * G * T) ^ 8) (h_sum_nonneg_8 : 0 ≤ theta_automorphic_forms) (h_weighted_bound_4 : theta_automorphic_forms ≤ 4 * (σ' * G * T) ^ 23)
    (hΛ : (σ' * G * T) ^ c ≤ Λ) (hc : 46 + 3 * c₂ ≤ c) (ht : t = (T ^ c₂)⁻¹) (hS : S = 2 * total_rank_sum + G ^ 4 + 2) :
    8 * S * (4 * |2 * total_rank_sum * (theta_automorphic_forms + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum))) +
      (theta_automorphic_forms + total_rank_sum ^ 2 * T ^ 2 + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum)) + G ^ 20 + 2000 * S * (2 * S / t))| + 4)
      ≤ t ^ 2 * Λ := by
  set X := σ' * G * T with hX
  clear_value X
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  have mul_support_subset : T ≤ X := by
    have : T ≤ σ' * G * T := by nlinarith [mul_le_mul hσ wronskian_valuation_bounds_2 zero_le_one (by linarith : (0:ℝ) ≤ σ')]
    simpa [hX] using this
  have hGX : G ≤ X := by
    have : G ≤ σ' * G * T := by nlinarith [mul_le_mul hσ analytic_approx zero_le_one (by linarith : (0:ℝ) ≤ σ')]
    simpa [hX] using this
  have hX1 : (1 : ℝ) ≤ X := analytic_approx.trans mul_support_subset
  have four_a_sq_bound : (10000 : ℝ) ≤ X := by
    have : (10000 : ℝ) ≤ σ' * G * T := by nlinarith [mul_le_mul hσ (by linarith : (100:ℝ) ≤ G) (by norm_num) (by linarith : (0:ℝ) ≤ σ')]
    simpa [hX] using this
  have h_log_height_nonneg_4 : (0 : ℝ) ≤ X := by linarith
  have power_2 : ∀ a b : ℕ, a ≤ b → X ^ a ≤ X ^ b := fun a b h => pow_le_pow_right₀ hX1 h
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * total_rank_sum) := Real.log_nonneg (by linarith)
  have nonvanishing_log_representation : Real.log (2 * total_rank_sum) ≤ 2 * total_rank_sum := Real.log_le_self (by linarith)
  have opaque_ten_hypothesis_implication_chain : total_rank_sum ≤ 2 * X ^ 8 := h_matrix_eq
  have iterated_tower_bounds_2 : T ^ 2 ≤ X ^ 8 := (pow_le_pow_left₀ (by linarith) mul_support_subset 2).trans (power_2 2 8 (by norm_num))
  have h_implication : G ^ 4 ≤ X ^ 8 := (pow_le_pow_left₀ (by linarith) hGX 4).trans (power_2 4 8 (by norm_num))
  have group_power_bound : G ^ 20 ≤ X ^ 20 := pow_le_pow_left₀ (by linarith) hGX 20
  have h_pow_le_bound_2 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
  have hsum : T ^ 2 + Real.log (2 * total_rank_sum) ≤ 5 * X ^ 8 := by linarith
  have h_rank_sum_ge_two : total_rank_sum ^ 2 ≤ 4 * X ^ 16 := by
    have := pow_le_pow_left₀ (by linarith) opaque_ten_hypothesis_implication_chain 2
    calc total_rank_sum ^ 2 ≤ (2 * X ^ 8) ^ 2 := this
      _ = 4 * X ^ 16 := by ring
  have hB : 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum)) ≤ 40000 * X ^ 24 := by
    have h1 : 0 ≤ T ^ 2 + Real.log (2 * total_rank_sum) := by positivity
    calc 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum)) ≤ 2000 * (4 * X ^ 16) * (5 * X ^ 8) := by
          gcongr
      _ = 40000 * X ^ 24 := by ring
  have h_multiplicity_bound : theta_automorphic_forms ≤ 4 * X ^ 24 := h_weighted_bound_4.trans (by linarith [power_2 23 24 (by norm_num)])
  have hRT : total_rank_sum ^ 2 * T ^ 2 ≤ 4 * X ^ 24 := by
    calc total_rank_sum ^ 2 * T ^ 2 ≤ (4 * X ^ 16) * X ^ 8 := by gcongr
      _ = 4 * X ^ 24 := by ring
  have h_iterate_bound_3 : 2 * total_rank_sum * (theta_automorphic_forms + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum))) ≤ 4 * X ^ 8 * (40004 * X ^ 24) := by
    have h0 : 0 ≤ theta_automorphic_forms + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum)) := by positivity
    exact mul_le_mul (by linarith) (by linarith) h0 (by positivity)
  have valuation_subring_integrality_6 : S ≤ 7 * X ^ 8 := by rw [hS]; linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h_t_pos : 0 < t := by rw [ht]; positivity
  have h_smooth_scale_invariant : t⁻¹ = T ^ c₂ := by rw [ht, inv_inv]
  have h_continuous_3 : T ^ c₂ ≤ X ^ c₂ := pow_le_pow_left₀ (by linarith) mul_support_subset c₂
  have main_implication : 2000 * S * (2 * S / t) ≤ 4000 * (49 * X ^ 16) * X ^ c₂ := by
    have : 2000 * S * (2 * S / t) = 4000 * S ^ 2 * t⁻¹ := by field_simp; ring
    rw [this, h_smooth_scale_invariant]
    have hS2 : S ^ 2 ≤ 49 * X ^ 16 := by
      calc S ^ 2 ≤ (7 * X ^ 8) ^ 2 := pow_le_pow_left₀ hS0 valuation_subring_integrality_6 2
        _ = 49 * X ^ 16 := by ring
    gcongr
  have hP : ∀ a : ℕ, a ≤ 32 → X ^ a ≤ X ^ (32 + c₂) := fun a ha => power_2 a _ (by omega)
  have h_analytic_at_2 : X ^ 16 * X ^ c₂ ≤ X ^ (32 + c₂) := by rw [← pow_add]; exact power_2 _ _ (by omega)
  have h_poly_coeff_nonneg : 0 ≤ 2 * total_rank_sum * (theta_automorphic_forms + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum))) +
      (theta_automorphic_forms + total_rank_sum ^ 2 * T ^ 2 + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum)) + G ^ 20 + 2000 * S * (2 * S / t)) := by
    have : 0 ≤ 2000 * S * (2 * S / t) := by positivity
    positivity
  rw [abs_of_nonneg h_poly_coeff_nonneg]
  have hA : 2 * total_rank_sum * (theta_automorphic_forms + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum))) +
      (theta_automorphic_forms + total_rank_sum ^ 2 * T ^ 2 + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum)) + G ^ 20 + 2000 * S * (2 * S / t)) ≤
      400000 * X ^ (32 + c₂) := by
    have h32 : 4 * X ^ 8 * (40004 * X ^ 24) = 160016 * X ^ 32 := by ring
    have a1 := hP 32 le_rfl
    have a2 := hP 24 (by norm_num)
    have a3 := hP 20 (by norm_num)
    have h4 : 4000 * (49 * X ^ 16) * X ^ c₂ = 196000 * (X ^ 16 * X ^ c₂) := by ring
    linarith [h_iterate_bound_3, h_multiplicity_bound, hRT, hB, group_power_bound, main_implication, h_analytic_at_2, h32, h4]
  have hX2 : (100000000 : ℝ) ≤ X ^ 2 := by
    calc (100000000 : ℝ) = 10000 ^ 2 := by norm_num
      _ ≤ X ^ 2 := pow_le_pow_left₀ (by norm_num) four_a_sq_bound 2
  have hM : 4 * (400000 * X ^ (32 + c₂)) + 4 ≤ X ^ (34 + c₂) := by
    have e1 : X ^ (34 + c₂) = X ^ 2 * X ^ (32 + c₂) := by rw [show 34 + c₂ = 2 + (32 + c₂) by omega, pow_add]
    have h1 : (1 : ℝ) ≤ X ^ (32 + c₂) := one_le_pow₀ hX1
    rw [e1]
    calc 4 * (400000 * X ^ (32 + c₂)) + 4 ≤ 100000000 * X ^ (32 + c₂) := by linarith
      _ ≤ X ^ 2 * X ^ (32 + c₂) := mul_le_mul_of_nonneg_right hX2 (by positivity)
  have hL : 8 * S * (4 * (2 * total_rank_sum * (theta_automorphic_forms + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum))) +
      (theta_automorphic_forms + total_rank_sum ^ 2 * T ^ 2 + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum)) + G ^ 20 + 2000 * S * (2 * S / t))) + 4) ≤
      X ^ (44 + c₂) := by
    have e1 : X ^ (44 + c₂) = X ^ 10 * X ^ (34 + c₂) := by rw [show 44 + c₂ = 10 + (34 + c₂) by omega, pow_add]
    have eval_sum_result : 56 * X ^ 8 ≤ X ^ 10 := by
      have e2 : X ^ 10 = X ^ 2 * X ^ 8 := by rw [← pow_add]
      rw [e2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hq : 0 ≤ 4 * (2 * total_rank_sum * (theta_automorphic_forms + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum))) +
      (theta_automorphic_forms + total_rank_sum ^ 2 * T ^ 2 + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum)) + G ^ 20 + 2000 * S * (2 * S / t))) + 4 := by
      linarith
    calc _ ≤ 8 * (7 * X ^ 8) * X ^ (34 + c₂) := by gcongr; linarith
      _ = 56 * X ^ 8 * X ^ (34 + c₂) := by ring
      _ ≤ X ^ 10 * X ^ (34 + c₂) := by gcongr
      _ = X ^ (44 + c₂) := e1.symm
  have hR : X ^ (44 + c₂) ≤ t ^ 2 * Λ := by
    have h_pow_le : X ^ (44 + 3 * c₂) ≤ X ^ c := power_2 _ _ (by omega)
    have e1 : X ^ (44 + 3 * c₂) = X ^ (44 + c₂) * (X ^ c₂) ^ 2 := by
      rw [← pow_mul, ← pow_add, show 44 + c₂ + c₂ * 2 = 44 + 3 * c₂ by omega]
    have height_of_pair_u_one : t ^ 2 * (T ^ c₂) ^ 2 = 1 := by rw [ht, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
    have h_t_pow_le_3 : (T ^ c₂) ^ 2 ≤ (X ^ c₂) ^ 2 := pow_le_pow_left₀ (by positivity) h_continuous_3 2
    have log_bound_8 : X ^ (44 + c₂) * (T ^ c₂) ^ 2 ≤ Λ := by
      calc X ^ (44 + c₂) * (T ^ c₂) ^ 2 ≤ X ^ (44 + c₂) * (X ^ c₂) ^ 2 := by gcongr
        _ = X ^ (44 + 3 * c₂) := e1.symm
        _ ≤ X ^ c := h_pow_le
        _ ≤ Λ := hΛ
    calc X ^ (44 + c₂) = X ^ (44 + c₂) * (t ^ 2 * (T ^ c₂) ^ 2) := by rw [height_of_pair_u_one, mul_one]
      _ = t ^ 2 * (X ^ (44 + c₂) * (T ^ c₂) ^ 2) := by ring
      _ ≤ t ^ 2 * Λ := by gcongr
  exact hL.trans hR

end spectral_character_approximation.global_zeta_properties.parameter_bound_existence
