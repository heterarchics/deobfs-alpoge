module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_error_bound

theorem sieve_error_bound_sieve_error_bound_2 {o T G σ' k total_rank_sum NF S K Λ h_sum_d_bound energy_bound_upper vanishing_condition_set sh : ℝ} (c₁ c : ℕ)
    (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (hσ : 1 ≤ σ') (transition_matrix_existence : 0 ≤ k) (h_length_bound_2 : k ≤ T) (ho : o = (T ^ (c₁ + 10))⁻¹)
    (h_rank_sum_ne_zero : 0 ≤ total_rank_sum) (h_matrix_eq : total_rank_sum ≤ T * G ^ 7) (h_nf_nonneg : 0 ≤ NF) (hNF : NF ≤ k * (σ' * T + σ' + 4))
    (hS : S = total_rank_sum + NF + G ^ 4 + 2) (hK : K = o ^ 2 / (8 * S + 4 * total_rank_sum + 1))
    (sum_degree_nonneg : 0 ≤ h_sum_d_bound) (h_sum_eq_9 : h_sum_d_bound ≤ k * (σ' * G ^ 20))
    (h_iterate_bound_3 : energy_bound_upper = 2 * total_rank_sum * (h_sum_d_bound + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum))))
    (hfH : vanishing_condition_set = h_sum_d_bound + total_rank_sum ^ 2 * T ^ 2 + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum)))
    (hc : 3 * c₁ + 100 ≤ c) (hΛ : (σ' * G * T) ^ c ≤ Λ)
    (h_approx_cond_14 : sh ≤ (T ^ (c₁ + 10))⁻¹ + (T + 1) ^ 2 * (1 + T) / Λ) :
    sh + energy_bound_upper / (K * Λ) + (vanishing_condition_set + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) < 1 := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_min_spec : 0 < G := by linarith
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have h_sigma_exists : 0 < σ' := by linarith
  set P : ℝ := T ^ (c₁ + 10) with h_p_def_2
  have h_intro_var_7 : T ≤ P := le_self_pow₀ (by linarith) (by omega)
  have hP0 : 0 < P := by linarith
  have h_dim_bound_6 : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ wronskian_valuation_bounds_2 h
  have norm_pos_x : ∀ a : ℕ, 0 < G ^ a := fun a => pow_pos h_min_spec a
  have h_sigma_diff_supported : ∀ a : ℕ, G ^ a ≤ σ' * G ^ a := fun a => le_mul_of_one_le_left (norm_pos_x a).le hσ
  have h_alg_map_mem : k ≤ G := h_length_bound_2.trans h_ideal_gen_prop
  have h_quadratic_form_lattice_bounds : 1 ≤ G ^ 8 := one_le_pow₀ wronskian_valuation_bounds_2
  have h_rank_sum_le_g8 : total_rank_sum ≤ G ^ 8 := by
    calc total_rank_sum ≤ T * G ^ 7 := h_matrix_eq
      _ ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right h_ideal_gen_prop (norm_pos_x 7).le
      _ = G ^ 8 := by ring
  have h_nf_bound : NF ≤ 6 * σ' * G ^ 2 := by
    have a1 : σ' * T ≤ σ' * G := mul_le_mul_of_nonneg_left h_ideal_gen_prop h_sigma_exists.le
    have a2 : σ' ≤ σ' * G := le_mul_of_one_le_right h_sigma_exists.le wronskian_valuation_bounds_2
    have a3 : 1 ≤ σ' * G := one_le_mul_of_one_le_of_one_le hσ wronskian_valuation_bounds_2
    have opaque_X_property_from_group_data : σ' * T + σ' + 4 ≤ 6 * σ' * G := by linarith
    calc NF ≤ k * (σ' * T + σ' + 4) := hNF
      _ ≤ G * (6 * σ' * G) := mul_le_mul h_alg_map_mem opaque_X_property_from_group_data (by positivity) h_min_spec.le
      _ = 6 * σ' * G ^ 2 := by ring
  have valuation_subring_integrality_6 : S ≤ 10 * σ' * G ^ 8 := by
    have h1 := h_dim_bound_6 2 8 (by norm_num)
    have h2 := h_dim_bound_6 4 8 (by norm_num)
    have h4 : σ' * G ^ 2 ≤ σ' * G ^ 8 := mul_le_mul_of_nonneg_left h1 h_sigma_exists.le
    have h5 := h_sigma_diff_supported 8
    rw [hS]
    linarith
  have hS2 : 2 ≤ S := by
    have := (norm_pos_x 4).le
    rw [hS]
    linarith
  set den : ℝ := 8 * S + 4 * total_rank_sum + 1 with rename_eq_x
  have h_denom_witness : 0 < den := by linarith
  have hden : den ≤ 85 * σ' * G ^ 8 := by
    have h5 := h_sigma_diff_supported 8
    linarith
  have h_sigma_bound_3 : h_sum_d_bound ≤ σ' * G ^ 21 := by
    calc h_sum_d_bound ≤ k * (σ' * G ^ 20) := h_sum_eq_9
      _ ≤ G * (σ' * G ^ 20) := mul_le_mul_of_nonneg_right h_alg_map_mem (by positivity)
      _ = σ' * G ^ 21 := by ring
  have nonvanishing_log_representation : Real.log (2 * total_rank_sum) ≤ 2 * G ^ 8 := (Real.log_le_self (by positivity)).trans (by linarith)
  have iterated_tower_bounds_2 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 2
  have hL : T ^ 2 + Real.log (2 * total_rank_sum) ≤ 3 * G ^ 8 := by
    have := h_dim_bound_6 2 8 (by norm_num)
    linarith
  have h_rank_sum_ge_two : total_rank_sum ^ 2 ≤ G ^ 16 := by
    calc total_rank_sum ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ h_rank_sum_ne_zero h_rank_sum_le_g8 2
      _ = G ^ 16 := by ring
  have hW : 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum)) ≤ 6000 * G ^ 24 := by
    calc 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum)) ≤ 2000 * total_rank_sum ^ 2 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ 2000 * G ^ 16 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_rank_sum_ge_two (by norm_num)) (by positivity)
      _ = 6000 * G ^ 24 := by ring
  have h_pow_le_mul_3 : σ' * G ^ 21 ≤ σ' * G ^ 24 := mul_le_mul_of_nonneg_left (h_dim_bound_6 21 24 (by norm_num)) h_sigma_exists.le
  have h_sq_le_pow4 := h_sigma_diff_supported 24
  have h_energy_bound_4 : energy_bound_upper ≤ 12002 * σ' * G ^ 32 := by
    rw [h_iterate_bound_3]
    have hY : h_sum_d_bound + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum)) ≤ 6001 * σ' * G ^ 24 := by linarith
    calc 2 * total_rank_sum * (h_sum_d_bound + 2000 * total_rank_sum ^ 2 * (T ^ 2 + Real.log (2 * total_rank_sum))) ≤ 2 * total_rank_sum * (6001 * σ' * G ^ 24) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ 2 * G ^ 8 * (6001 * σ' * G ^ 24) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 12002 * σ' * G ^ 32 := by ring
  have h_vanishing_bound : vanishing_condition_set ≤ 6002 * σ' * G ^ 24 := by
    rw [hfH]
    have h1 : total_rank_sum ^ 2 * T ^ 2 ≤ G ^ 16 * G ^ 2 := mul_le_mul h_rank_sum_ge_two iterated_tower_bounds_2 (by positivity) (by positivity)
    have h2 : G ^ 16 * G ^ 2 ≤ σ' * G ^ 24 := by
      calc G ^ 16 * G ^ 2 = G ^ 18 := by ring
        _ ≤ G ^ 24 := h_dim_bound_6 18 24 (by norm_num)
        _ ≤ σ' * G ^ 24 := h_sq_le_pow4
    linarith
  have q_ge_four : 2000 * S * (2 * S / o) = 4000 * S ^ 2 * P := by
    rw [ho, div_inv_eq_mul]; ring
  have h_sq_bound : S ^ 2 ≤ 100 * σ' ^ 2 * G ^ 16 := by
    calc S ^ 2 ≤ (10 * σ' * G ^ 8) ^ 2 := pow_le_pow_left₀ (by linarith) valuation_subring_integrality_6 2
      _ = 100 * σ' ^ 2 * G ^ 16 := by ring
  have exp_simplify : 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16 * P) := by
    have : 4000 * S ^ 2 ≤ 400000 * (σ' ^ 2 * G ^ 16) := by linarith
    calc 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16) * P := mul_le_mul_of_nonneg_right this hP0.le
      _ = 400000 * (σ' ^ 2 * G ^ 16 * P) := by ring
  set Z : ℝ := σ' ^ 2 * G ^ 32 * P with h_z_def
  have h_z_nonneg : 0 ≤ Z := by positivity
  have h_involution : σ' ≤ σ' ^ 2 := by nlinarith
  have derivation_pair_in_closure : σ' * G ^ 32 ≤ Z := by
    calc σ' * G ^ 32 ≤ σ' ^ 2 * G ^ 32 := mul_le_mul_of_nonneg_right h_involution (norm_pos_x 32).le
      _ ≤ σ' ^ 2 * G ^ 32 * P := le_mul_of_one_le_right (by positivity) (by linarith)
  have total_scale : σ' * G ^ 24 ≤ σ' * G ^ 32 := mul_le_mul_of_nonneg_left (h_dim_bound_6 24 32 (by norm_num)) h_sigma_exists.le
  have power_p_minus_one_in_closure : G ^ 20 ≤ σ' * G ^ 32 := (h_dim_bound_6 20 32 (by norm_num)).trans (h_sigma_diff_supported 32)
  have four_vector_interleave : σ' ^ 2 * G ^ 16 * P ≤ Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_dim_bound_6 16 32 (by norm_num)) (by positivity)) hP0.le
  have h_root_intro : energy_bound_upper + (vanishing_condition_set + G ^ 20 + 2000 * S * (2 * S / o)) ≤ 500000 * Z := by
    rw [q_ge_four]
    linarith
  have five_times_bound : 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) ≤ Λ := by
    have hb1 : 1 ≤ σ' * G * T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hσ wronskian_valuation_bounds_2) (by linarith)
    have h1 : (σ' * G * T) ^ (3 * c₁ + 100) ≤ Λ := le_trans (pow_le_pow_right₀ hb1 hc) hΛ
    rw [mul_pow, mul_pow] at h1
    have e1 : σ' ^ 3 ≤ σ' ^ (3 * c₁ + 100) := pow_le_pow_right₀ hσ (by omega)
    have e2 : G ^ 40 ≤ G ^ (3 * c₁ + 100) := h_dim_bound_6 _ _ (by omega)
    have eval_rename_sum_inr_eq_aeval_map : 10 ^ 12 * P ^ 3 ≤ T ^ (3 * c₁ + 100) := by
      have e : T ^ (3 * c₁ + 100) = T ^ 70 * P ^ 3 := by
        rw [h_p_def_2, ← pow_mul, ← pow_add]
        congr 1
        ring
      rw [e]
      have h_seven_ne_zero : (10 : ℝ) ^ 12 ≤ T ^ 70 :=
        calc (10 : ℝ) ^ 12 ≤ 100 ^ 70 := by norm_num
          _ ≤ T ^ 70 := pow_le_pow_left₀ (by norm_num) hT 70
      exact mul_le_mul_of_nonneg_right h_seven_ne_zero (by positivity)
    calc 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) = σ' ^ 3 * G ^ 40 * (10 ^ 12 * P ^ 3) := by ring
      _ ≤ σ' ^ (3 * c₁ + 100) * G ^ (3 * c₁ + 100) * T ^ (3 * c₁ + 100) :=
          mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) eval_rename_sum_inr_eq_aeval_map (by positivity) (by positivity)
      _ ≤ Λ := h1
  have h_log_height_nonneg_4 : 0 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by positivity
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) five_times_bound
  have pred_trace : energy_bound_upper / (K * Λ) + (vanishing_condition_set + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) ≤ 1 / 100 := by
    rw [← add_div]
    have h_compact : K * Λ = Λ / (den * P ^ 2) := by
      rw [hK, ho]
      field_simp
    rw [h_compact, div_div_eq_mul_div, div_le_iff₀ h_norm_nonzero]
    calc (energy_bound_upper + (vanishing_condition_set + G ^ 20 + 2000 * S * (2 * S / o))) * (den * P ^ 2)
        ≤ (500000 * Z) * (den * P ^ 2) := mul_le_mul_of_nonneg_right h_root_intro (by positivity)
      _ ≤ (500000 * Z) * (85 * σ' * G ^ 8 * P ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hden (by positivity)) (by positivity)
      _ = 42500000 * (σ' ^ 3 * G ^ 40 * P ^ 3) := by rw [h_z_def]; ring
      _ ≤ 1 / 100 * Λ := by linarith
  have h_component_weight_2 : sh ≤ 1 / 50 := by
    have h1 : P⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (T + 1) ^ 2 * (1 + T) / Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ h_norm_nonzero]
      have h3 : (T + 1) ^ 2 * (1 + T) ≤ 8 * T ^ 3 := by
        have h4 : (T + 1) ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        calc (T + 1) ^ 2 * (1 + T) = (T + 1) ^ 3 := by ring
          _ ≤ (2 * T) ^ 3 := h4
          _ = 8 * T ^ 3 := by ring
      have h5 : T ^ 3 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by
        calc T ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ valuation_subring_integral.le h_intro_var_7 3
          _ ≤ σ' ^ 3 * G ^ 40 * P ^ 3 :=
            le_mul_of_one_le_left (by positivity)
              (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hσ) (one_le_pow₀ wronskian_valuation_bounds_2))
      linarith
    linarith
  linarith

end spectral_character_approximation.global_zeta_properties.sieve_error_bound
