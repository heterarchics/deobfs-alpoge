module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

open Classical

theorem root_monotonicity_2 {a T : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ T) :
    a ≤ T ^ ((n : ℝ)⁻¹) := by
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem uniform_bound_existence_asymptotic_existence_and_bound_estimates (pair_zmod_function_space scalar_multiple_of_set_sequence : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (Θ : ℝ) (sc : sieve_parameter_context) (h η ε₁ : ℝ) (r κ norm_squared_bound M : ℕ),
    threshold_conditions c Θ sc h η M → M = norm_squared_bound * κ * (r + 1) → 1 ≤ r → 1 ≤ norm_squared_bound → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → sc.T ^ c ≤ h →
    (r : ℝ) ≤ max Θ pair_zmod_function_space ∧ (κ : ℝ) ≤ max Θ pair_zmod_function_space ∧ ε₁⁻¹ ≤ max Θ pair_zmod_function_space ∧ Real.log sc.Y ≤ max Θ pair_zmod_function_space ∧ 100 ≤ max Θ pair_zmod_function_space ∧
      (pair_zmod_function_space : ℝ) ≤ max Θ pair_zmod_function_space ∧ max Θ pair_zmod_function_space ^ scalar_multiple_of_set_sequence ≤ sc.T ∧
      (∃ R : ℕ, 2 / 5 * h * max Θ pair_zmod_function_space ^ pair_zmod_function_space ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T) ∧
      (r : ℝ) ≤ sc.T ∧ (norm_squared_bound : ℝ) ≤ sc.T ∧ 1 ≤ κ ∧
      2 * ((r : ℝ) + ((0 : ℝ≥0) : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) ∧ (M : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨(pair_zmod_function_space + 1) * (scalar_multiple_of_set_sequence + pair_zmod_function_space + 1) + 3001, fun c hc Θ sc h η ε₁ r κ norm_squared_bound M hS hM hr cont_diff_composed hε0 epsilon_minus_one_mem h_param_16 hκ hh => ?_⟩
  have hΘ : (100 : ℝ) ≤ Θ := hS.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have exp_lower_bound : Θ ^ c ≤ sc.T := hS.pow_le
  have pow_eq_tau : ∀ n : ℕ, n ≤ c → Θ ^ n ≤ sc.T := fun n hn => (pow_le_pow_right₀ h_defect_lower_bound hn).trans exp_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := (one_le_pow₀ h_defect_lower_bound).trans exp_lower_bound
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := by simpa using pow_eq_tau 1 (by omega)
  have h_indep_family_2 : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
  have h_mem_t : sc.T ≤ h := h_indep_family_2.trans hh
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
  have eval_sum_result : (10 : ℝ) ≤ ε₁⁻¹ := by
    have := one_div_le_one_div_of_le hε0 epsilon_minus_one_mem
    simpa using this
  have h_kappa_ge_one : 1 ≤ κ := by
    rw [hκ]
    exact Nat.ceil_pos.mpr (pow_pos (by linarith) 2)
  have mul_pos_bound : 0 < norm_squared_bound * κ := Nat.mul_pos (by omega) (by omega)
  have h_kappa_le_m : κ ≤ M := by
    rw [hM]
    calc κ ≤ norm_squared_bound * κ := Nat.le_mul_of_pos_left κ (by omega)
      _ ≤ norm_squared_bound * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hrM : r + 1 ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_left (r + 1) mul_pos_bound
  have hm_root : norm_squared_bound ≤ M := by
    rw [hM]
    calc norm_squared_bound ≤ norm_squared_bound * κ := Nat.le_mul_of_pos_right norm_squared_bound (by omega)
      _ ≤ norm_squared_bound * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h_card_bound_59 : (M : ℝ) ≤ Θ := hS.names
  have r_le_theta : (r : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show r ≤ M by omega)) h_card_bound_59
  have kappa_le_theta : (κ : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_kappa_le_m) h_card_bound_59
  have n_le_theta : (norm_squared_bound : ℝ) ≤ Θ := le_trans (by exact_mod_cast hm_root) h_card_bound_59
  have theta_le_max : Θ ≤ max Θ (pair_zmod_function_space : ℝ) := le_max_left _ _
  have sum_f_eq_zero : (pair_zmod_function_space : ℝ) ≤ max Θ (pair_zmod_function_space : ℝ) := le_max_right _ _
  have hensel_result : 0 ≤ max Θ (pair_zmod_function_space : ℝ) := by linarith
  have pair_zmod_bound : (pair_zmod_function_space : ℝ) ≤ Θ ^ (pair_zmod_function_space + 1) := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) (pair_zmod_function_space + 1)
    rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at h1
    push_cast at h1
    have h2 : (0 : ℝ) ≤ (pair_zmod_function_space : ℝ) := Nat.cast_nonneg pair_zmod_function_space
    nlinarith
  have theta_le_theta_sq : Θ ≤ Θ ^ (pair_zmod_function_space + 1) := by simpa using pow_le_pow_right₀ h_defect_lower_bound (show 1 ≤ pair_zmod_function_space + 1 by omega)
  have c_pow_seven_le_pow : max Θ (pair_zmod_function_space : ℝ) ≤ Θ ^ (pair_zmod_function_space + 1) := max_le theta_le_theta_sq pair_zmod_bound
  have c_power_form : ∀ n : ℕ, n ≤ scalar_multiple_of_set_sequence + pair_zmod_function_space + 1 → max Θ (pair_zmod_function_space : ℝ) ^ n ≤ sc.T := fun n hn => by
    calc max Θ (pair_zmod_function_space : ℝ) ^ n ≤ (Θ ^ (pair_zmod_function_space + 1)) ^ n := pow_le_pow_left₀ hensel_result c_pow_seven_le_pow n
      _ = Θ ^ ((pair_zmod_function_space + 1) * n) := by rw [← pow_mul]
      _ ≤ sc.T := pow_eq_tau _ (le_trans (Nat.mul_le_mul_left _ hn) (by omega))
  have nonvanishing_log_representation : Real.log sc.Y ≤ max Θ (pair_zmod_function_space : ℝ) := by
    by_cases hY : Real.log sc.Y ≤ 0
    · linarith
    · have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.h_threshold_8
      have := hS.param_b_n_k_product
      nlinarith
  have iterated_tower_bounds_2 : 2 * max Θ (pair_zmod_function_space : ℝ) ^ pair_zmod_function_space ≤ sc.T := by
    calc 2 * max Θ (pair_zmod_function_space : ℝ) ^ pair_zmod_function_space ≤ max Θ (pair_zmod_function_space : ℝ) * max Θ (pair_zmod_function_space : ℝ) ^ pair_zmod_function_space := by gcongr; linarith
      _ = max Θ (pair_zmod_function_space : ℝ) ^ (pair_zmod_function_space + 1) := by ring
      _ ≤ sc.T := c_power_form _ (by omega)
  have hR : ∃ R : ℕ, 2 / 5 * h * max Θ (pair_zmod_function_space : ℝ) ^ pair_zmod_function_space ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T := by
    have hp0 : 0 ≤ 2 / 5 * h * max Θ (pair_zmod_function_space : ℝ) ^ pair_zmod_function_space := by
      have := pow_nonneg hensel_result pair_zmod_function_space
      positivity
    refine ⟨⌈2 / 5 * h * max Θ (pair_zmod_function_space : ℝ) ^ pair_zmod_function_space⌉₊, Nat.le_ceil _, ?_⟩
    have hc' := Nat.ceil_lt_add_one hp0
    have e1 := mul_le_mul_of_nonneg_left (show max Θ (pair_zmod_function_space : ℝ) ^ pair_zmod_function_space ≤ sc.T / 2 by linarith) height_bound_with_discriminant_height_and_lattice_definitions
    have e2 : 100 * 100 ≤ h * sc.T := mul_le_mul (by linarith) (by linarith) (by norm_num) height_bound_with_discriminant_height_and_lattice_definitions
    nlinarith
  have h_n0_lower : (Θ ^ 2) ^ 100 ≤ sc.T := by rw [← pow_mul]; exact pow_eq_tau _ (by omega)
  have theta_pow_bound_3 : (Θ ^ 3) ^ 1000 ≤ sc.T := by rw [← pow_mul]; exact pow_eq_tau _ (by omega)
  have h_bound_scaled := root_monotonicity_2 (by positivity) (by norm_num) h_n0_lower
  have h_root_mono := root_monotonicity_2 (by positivity) (by norm_num) theta_pow_bound_3
  push_cast at h_bound_scaled h_root_mono
  refine ⟨r_le_theta.trans theta_le_max, kappa_le_theta.trans theta_le_max, h_param_16.trans theta_le_max, nonvanishing_log_representation, hΘ.trans theta_le_max, sum_f_eq_zero, c_power_form scalar_multiple_of_set_sequence (by omega), hR,
    r_le_theta.trans h_scaled_bound_le_threshold, n_le_theta.trans h_scaled_bound_le_threshold, h_kappa_ge_one, ?_, ?_⟩
  · simp only [NNReal.coe_zero, add_zero]
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num]
    nlinarith
  · rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num]
    have theta_sum_bound : 2 * Θ ≤ Θ * Θ := by nlinarith
    have omega1_relation : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc (M : ℝ) * (2 * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul h_card_bound_59 theta_sum_bound (by linarith) (by linarith)
      _ = Θ ^ 3 := by ring
      _ ≤ sc.T ^ (1000 : ℝ)⁻¹ := h_root_mono

end spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates
