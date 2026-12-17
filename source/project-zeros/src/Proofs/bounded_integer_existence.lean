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

theorem existence_of_bounded_integer (pair_zmod_function_space scalar_multiple_of_set_sequence : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (T ε₁ : ℝ) (κ r q₁ q' : ℕ), 100 ≤ T → 0 < ε₁ → ε₁ ≤ 1 / 10 → 1 ≤ r → 1 ≤ κ → 1 ≤ q₁ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ q' → (C / ε₁) ^ (2 * r) * T ^ c ≤ q₁ →
    ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ q' ∧ ((pair_zmod_function_space : ℝ) / ε₁) ^ (2 * r) * ((κ : ℝ) * r) ^ pair_zmod_function_space * T ^ scalar_multiple_of_set_sequence ≤ N ∧
      (N : ℝ) * (pair_zmod_function_space : ℝ) ^ r * ((κ : ℝ) * r) ^ pair_zmod_function_space * T ^ 4 ≤ q' ∧
      (q₁ : ℝ) * (pair_zmod_function_space : ℝ) ^ r * ((κ : ℝ) * r) ^ pair_zmod_function_space * T ^ scalar_multiple_of_set_sequence ≤ N ∧ ((pair_zmod_function_space : ℝ) / ε₁) ^ r * T ^ scalar_multiple_of_set_sequence ≤ q₁ := by
  refine ⟨(pair_zmod_function_space : ℝ) + 1, by have : (0 : ℝ) ≤ pair_zmod_function_space := Nat.cast_nonneg _; linarith, scalar_multiple_of_set_sequence + 5, ?_⟩
  intro C hC c hc T ε₁ κ r q₁ q' hT hε hε' hr hκ hq₁ hq' h_in_weight_le
  have cast_nonneg_2 : (0 : ℝ) ≤ pair_zmod_function_space := Nat.cast_nonneg _
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have spectrum_map_comp : (1 : ℝ) ≤ C := by linarith
  have pair_zmod_le_c : (pair_zmod_function_space : ℝ) ≤ C := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max (pair_zmod_function_space : ℝ) 1 := ⟨_, rfl⟩
  have hD1 : (1 : ℝ) ≤ D := hD ▸ le_max_right _ _
  have h_irred_poly : D ≤ C := hD ▸ max_le pair_zmod_le_c spectrum_map_comp
  have pair_zmod_le_d : (pair_zmod_function_space : ℝ) ≤ D := hD ▸ le_max_left _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (κ : ℝ) * r := ⟨_, rfl⟩
  have h_kappa_ge_one : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA1 : (1 : ℝ) ≤ A := hA ▸ one_le_mul_of_one_le_of_one_le h_kappa_ge_one hr1
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  rw [Nat.cast_mul, ← hA] at hq'
  rw [← hA]
  have one_le_c_div_eps : (1 : ℝ) ≤ C / ε₁ := by rw [le_div_iff₀ hε]; linarith
  have h_continuous_3 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ analytic_approx
  have h_pow_le_33 : T ^ scalar_multiple_of_set_sequence ≤ T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  have h_ratio_pow_bound_2 : ((pair_zmod_function_space : ℝ) / ε₁) ^ r ≤ (C / ε₁) ^ (2 * r) :=
    (pow_le_pow_left₀ (div_nonneg cast_nonneg_2 hε.le) (div_le_div_of_nonneg_right pair_zmod_le_c hε.le) r).trans
      (pow_le_pow_right₀ one_le_c_div_eps (by omega))
  have char_times_second_deriv : ((pair_zmod_function_space : ℝ) / ε₁) ^ (2 * r) ≤ q₁ :=
    calc ((pair_zmod_function_space : ℝ) / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
          pow_le_pow_left₀ (div_nonneg cast_nonneg_2 hε.le) (div_le_div_of_nonneg_right pair_zmod_le_c hε.le) _
      _ ≤ (C / ε₁) ^ (2 * r) * T ^ c := le_mul_of_one_le_right (by positivity) h_continuous_3
      _ ≤ q₁ := h_in_weight_le
  have norm_quotient_ge_one : (1 : ℝ) ≤ D ^ r := one_le_pow₀ hD1
  have h_intro_var_13 : (1 : ℝ) ≤ A ^ pair_zmod_function_space := one_le_pow₀ hA1
  have one_le_t_pow_ck : (1 : ℝ) ≤ T ^ scalar_multiple_of_set_sequence := one_le_pow₀ analytic_approx
  have pow_pos_bound_2 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ analytic_approx
  have pair_zmod_pow_le_d : (pair_zmod_function_space : ℝ) ^ r ≤ D ^ r := pow_le_pow_left₀ cast_nonneg_2 pair_zmod_le_d r
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (q₁ : ℝ) * D ^ r * A ^ pair_zmod_function_space * T ^ scalar_multiple_of_set_sequence := ⟨_, rfl⟩
  have hX1 : (1 : ℝ) ≤ X := hX ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le integral_valued_implies_bounded_denominator norm_quotient_ge_one) h_intro_var_13) one_le_t_pow_ck
  have h_log_height_nonneg_4 : (0 : ℝ) ≤ X := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈X⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨N, by omega, ?_⟩
  have hNX : X ≤ (N : ℝ) := by rw [hN]; push_cast; linarith [Nat.le_ceil X]
  have h_scaled_bound_8 : (N : ℝ) ≤ 3 * X := by rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one h_log_height_nonneg_4]
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = D ^ r * A ^ pair_zmod_function_space * T ^ 4 := ⟨_, rfl⟩
  have spectrum_map_composition_2 : (1 : ℝ) ≤ F := hF ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le norm_quotient_ge_one h_intro_var_13) pow_pos_bound_2
  have log_bound_8 : 3 * X * F ≤ q' := by
    have e1 : 3 * X * F = q₁ * (D ^ r * D ^ r) * (A ^ pair_zmod_function_space * A ^ pair_zmod_function_space) * (3 * (T ^ scalar_multiple_of_set_sequence * T ^ 4)) := by
      rw [hX, hF]; ring
    have choice_2_aI1_n1_le_k0_2T : D ^ r * D ^ r ≤ C ^ (2 * r) := by
      rw [← pow_add, two_mul]; exact pow_le_pow_left₀ (by linarith) h_irred_poly _
    have choice_a_n1_bound : A ^ pair_zmod_function_space * A ^ pair_zmod_function_space ≤ A ^ (2 * C) := by
      rw [← pow_add, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hA1
      push_cast; linarith
    have card_le_two_pow_T : 3 * (T ^ scalar_multiple_of_set_sequence * T ^ 4) ≤ T ^ (2 * c) := by
      rw [← pow_add]
      calc 3 * T ^ (scalar_multiple_of_set_sequence + 4) ≤ T * T ^ (scalar_multiple_of_set_sequence + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = T ^ (scalar_multiple_of_set_sequence + 5) := by ring
        _ ≤ T ^ (2 * c) := pow_le_pow_right₀ analytic_approx (by omega)
    have zero_character_bounded_denominator : (0 : ℝ) ≤ q₁ := by linarith
    have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := by linarith
    rw [e1]
    refine le_trans ?_ hq'
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left choice_2_aI1_n1_le_k0_2T zero_character_bounded_denominator) choice_a_n1_bound (by positivity)
      (by positivity)) card_le_two_pow_T (by positivity)
      (mul_nonneg (by positivity) (Real.rpow_nonneg h_poly_coeff_nonneg _))
  have h_second_component_19 : (0 : ℝ) ≤ A ^ pair_zmod_function_space := by linarith
  have power_nonneg : (0 : ℝ) ≤ T ^ scalar_multiple_of_set_sequence := by linarith
  have h_growth_bound_6 : (0 : ℝ) ≤ T ^ 4 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (N : ℝ) ≤ 3 * X := h_scaled_bound_8
      _ ≤ 3 * X * F := le_mul_of_one_le_right (by linarith) spectrum_map_composition_2
      _ ≤ q' := log_bound_8
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (char_times_second_deriv.trans (le_mul_of_one_le_right (by linarith) norm_quotient_ge_one)) h_second_component_19) power_nonneg
  · calc (N : ℝ) * (pair_zmod_function_space : ℝ) ^ r * A ^ pair_zmod_function_space * T ^ 4 = N * ((pair_zmod_function_space : ℝ) ^ r * A ^ pair_zmod_function_space * T ^ 4) := by ring
      _ ≤ 3 * X * F := by
          rw [hF]
          exact mul_le_mul h_scaled_bound_8 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pair_zmod_pow_le_d h_second_component_19)
            h_growth_bound_6) (by positivity) (by linarith)
      _ ≤ q' := log_bound_8
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left pair_zmod_pow_le_d (by linarith)) h_second_component_19) power_nonneg
  · exact le_trans (mul_le_mul h_ratio_pow_bound_2 h_pow_le_33 power_nonneg (by positivity)) h_in_weight_le

end spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates
