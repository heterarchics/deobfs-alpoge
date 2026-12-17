module

public import Proofs.lattice_encoding_bounds
public import Proofs.coefficient_lattice_bounds
public import Proofs.weight_profile_sieve
public import Proofs.upper_bound_rat_estimate
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.approximation_transfer
public import Proofs.zmod_equidistribution_projection
public import Proofs.independent_product_pairing
public import Proofs.sieved_vector_bounds


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.iterative_approximation_estimates.sieve_decay_level3_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter

theorem bound_d_times_extended_combination {sc : sieve_parameter_context} (hT : sieve_condition sc) {M Λ : ℝ} (omega1_relation : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_norm_nonzero : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    sieve_decay_level3 sc / 2 * Real.sqrt M + Λ * sqrt_three_tau_power_plus_tau_h (M * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ sieve_decay_power sc 9 := by
  obtain ⟨h_t_upper, -, -⟩ := hT
  generalize ht_def : sc.T = T at hM hΛ h_t_upper ⊢
  have pow_k_eq_16 : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_t_upper
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by norm_num) pow_k_eq_16
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) pow_k_eq_16
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have hc : sieve_decay_level3 sc = T ^ (-(1 / 27 : ℝ)) := by
    rw [sieve_decay_level3, sieve_decay_power, ht_def]; norm_num
  have exp_neg9_bound : sieve_decay_power sc 9 = (T ^ ((1 / 3 : ℝ) ^ 9))⁻¹ := by
    rw [sieve_decay_power, ht_def, Real.rpow_neg valuation_subring_integral.le]
  rw [exp_neg9_bound]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = T ^ ((1 / 3 : ℝ) ^ 9) := ⟨_, rfl⟩
  rw [← hb]
  have corollary_Q : 0 < b := hb ▸ Real.rpow_pos_of_pos valuation_subring_integral _
  have height_eq_one_when_in_ring : sieve_decay_level3 sc / 2 * Real.sqrt M ≤ b⁻¹ / 2 := by
    rw [hc]
    have exp_nilpotent_intertiner : T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ b⁻¹ := by
      rw [← Real.rpow_add valuation_subring_integral, hb, ← Real.rpow_neg valuation_subring_integral.le]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    calc T ^ (-(1 / 27 : ℝ)) / 2 * Real.sqrt M ≤ T ^ (-(1 / 27 : ℝ)) / 2 * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ)) / 2 := by ring
      _ ≤ b⁻¹ / 2 := by linarith
  have g_nonzero_tau : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have root_le_t : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = T := Real.rpow_one T
  have hτ : M * (T ^ 4)⁻¹ ≤ (T ^ 3)⁻¹ := by
    calc M * (T ^ 4)⁻¹ ≤ T * (T ^ 4)⁻¹ := mul_le_mul_of_nonneg_right (hM.trans root_le_t) (by positivity)
      _ = (T ^ 3)⁻¹ := by
        rw [show T ^ 4 = T * T ^ 3 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ valuation_subring_integral.ne', one_mul]
  have pow_bound_le_2 : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow g_nonzero_tau hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg valuation_subring_integral.le]; norm_cast
  have hκ : sqrt_three_tau_power_plus_tau_h (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have opaque_X_property_from_group_data : 3 * (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ root_le_t (Real.rpow_nonneg valuation_subring_integral.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ valuation_subring_integral.ne', mul_one]
      have e2 : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [e2]; linarith
    rw [additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt opaque_X_property_from_group_data
  have h_sqrt_bound_9 : Λ * sqrt_three_tau_power_plus_tau_h (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ b⁻¹ / 2 := by
    have hab : T ^ (1 / 100 : ℝ) * b ≤ T ^ (1 / 2 : ℝ) := by
      rw [hb, ← Real.rpow_add valuation_subring_integral]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have hcc : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by rw [← Real.rpow_add valuation_subring_integral]; norm_num
    have main_bound_chain_3 : 4 ≤ T ^ (1 / 2 : ℝ) := by
      have bounded_rational_projection_from_linear_map : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [bounded_rational_projection_from_linear_map]; exact Real.rpow_le_rpow (by norm_num) pow_k_eq_16 (by norm_num)
    have key : 4 * (T ^ (1 / 100 : ℝ) * b) ≤ T := by
      calc 4 * (T ^ (1 / 100 : ℝ) * b) ≤ 4 * T ^ (1 / 2 : ℝ) := by linarith
        _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right main_bound_chain_3 (Real.rpow_nonneg valuation_subring_integral.le _)
        _ = T := hcc
    have h_nonneg_expression : 0 ≤ sqrt_three_tau_power_plus_tau_h (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) := by rw [additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h]; exact Real.sqrt_nonneg _
    have hb' : b ≠ 0 := corollary_Q.ne'
    have hT' : T ≠ 0 := valuation_subring_integral.ne'
    calc Λ * sqrt_three_tau_power_plus_tau_h (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ h_nonneg_expression (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = (4 * (T ^ (1 / 100 : ℝ) * b) / T) * (b⁻¹ / 2) := by field_simp; ring
      _ ≤ 1 * (b⁻¹ / 2) := mul_le_mul_of_nonneg_right ((div_le_one valuation_subring_integral).2 key) (by positivity)
      _ = b⁻¹ / 2 := one_mul _
  linarith

end spectral_character_approximation.Base.iterative_approximation_estimates.sieve_decay_level3_2
