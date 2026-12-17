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

namespace spectral_character_approximation.Base.iterative_approximation_estimates.sieve_weight_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter

theorem sieve_weight_inequality {sc : sieve_parameter_context} (hT : sieve_condition sc) {M Λ : ℝ} (omega1_relation : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_norm_nonzero : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    Λ * sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + sieve_decay_power sc 3 + 2 * (sieve_decay_power sc 2 * Real.sqrt M) ≤ sieve_decay_power sc 9 := by
  obtain ⟨h_t_upper, -, -⟩ := hT
  have e2 : sieve_decay_power sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [spectral_character_approximation.zmod_equidistribution_main.sieve_decay_power]; norm_num
  have eval_rename_sum_inr_eq_aeval_map : sieve_decay_power sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [spectral_character_approximation.zmod_equidistribution_main.sieve_decay_power]; norm_num
  have bilinear_vanishing_main_implication : sieve_decay_power sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
  rw [e2, eval_rename_sum_inr_eq_aeval_map, bilinear_vanishing_main_implication]
  generalize ht_def : sc.T = T at hM hΛ h_t_upper ⊢
  have pow_k_eq_16 : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_t_upper
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by norm_num) pow_k_eq_16
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) pow_k_eq_16
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (-(1 / 27 : ℝ)) := ⟨_, rfl⟩
  rw [← hu]
  have h5 : (5 : ℝ) ≤ T ^ (1 / 54 : ℝ) := by
    have hp : (5 : ℝ) ^ 54 ≤ T :=
      calc (5 : ℝ) ^ 54 ≤ 10 ^ 54 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := h_t_upper
    have bounded_height_and_index_main_implication : (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := bounded_height_and_index_main_implication
      _ ≤ T ^ (1 / 54 : ℝ) := Real.rpow_le_rpow (by positivity) hp (by norm_num)
  have h4 : 5 * u ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
    have hs : u = T ^ (-(1 / 54 : ℝ)) * T ^ (-(1 / 54 : ℝ)) := by
      rw [hu, ← Real.rpow_add valuation_subring_integral]; norm_num
    have hpos : 0 < T ^ (1 / 54 : ℝ) := Real.rpow_pos_of_pos valuation_subring_integral _
    have hs1 : 5 * T ^ (-(1 / 54 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg valuation_subring_integral.le, ← div_eq_mul_inv, div_le_one hpos]; exact h5
    have pfaffian_as_determinant_of_submatrix : T ^ (-(1 / 54 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have hnn : 0 ≤ T ^ (-(1 / 54 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
    calc 5 * u = (5 * T ^ (-(1 / 54 : ℝ))) * T ^ (-(1 / 54 : ℝ)) := by rw [hs]; ring
      _ ≤ 1 * T ^ (-(1 / 54 : ℝ)) := mul_le_mul_of_nonneg_right hs1 hnn
      _ ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [one_mul]; exact pfaffian_as_determinant_of_submatrix
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have implies_euclidean_plane : 2 * (T ^ (-(1 / 9 : ℝ)) * Real.sqrt M) ≤ 2 * u := by
    have exp_nilpotent_intertiner : T ^ (-(1 / 9 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ u := by
      rw [hu, ← Real.rpow_add valuation_subring_integral]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg valuation_subring_integral.le (-(1 / 9 : ℝ)))
    linarith
  have root_le_t : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = T := Real.rpow_one T
  have g_nonzero_tau : 0 ≤ (T ^ 9)⁻¹ := by positivity
  have hτ : (T ^ 9)⁻¹ ≤ (T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num))
  have pow_bound_le_2 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow g_nonzero_tau hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg valuation_subring_integral.le]; norm_cast
  have hκ : sqrt_three_tau_power_plus_tau_h ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have opaque_X_property_from_group_data : 3 * ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) + (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ root_le_t (Real.rpow_nonneg valuation_subring_integral.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ valuation_subring_integral.ne', mul_one]
      have finrank_dual_sum : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [finrank_dual_sum]; linarith
    rw [additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt opaque_X_property_from_group_data
  have h_sqrt_bound_9 : Λ * sqrt_three_tau_power_plus_tau_h ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 * u := by
    have h_nonneg_expression : 0 ≤ sqrt_three_tau_power_plus_tau_h ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) := by
      rw [additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h]; exact Real.sqrt_nonneg _
    have exp_nilpotent_intertiner : T ^ (1 / 100 : ℝ) * T⁻¹ ≤ u := by
      rw [hu, ← Real.rpow_neg_one, ← Real.rpow_add valuation_subring_integral]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    calc Λ * sqrt_three_tau_power_plus_tau_h ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ h_nonneg_expression (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = 2 * (T ^ (1 / 100 : ℝ) * T⁻¹) := by ring
      _ ≤ 2 * u := by linarith
  linarith

end spectral_character_approximation.Base.iterative_approximation_estimates.sieve_weight_bound
