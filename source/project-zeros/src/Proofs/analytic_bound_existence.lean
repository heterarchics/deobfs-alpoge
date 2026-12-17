module

public import Proofs.ceil_logb_power_bounds
public import Proofs.real_power_log_bounds

@[expose] public section

open scoped NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve

open spectral_character_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem filtration_shift_parameters (w₀ : main_construction_data_additive_combinatorics_sieve L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (h_weakly_holomorphic : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    ∀ W : ℝ, ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤ W → W ≤ ((N * n * M : ℕ) : ℝ) * n →
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ w_bound : ℝ, x ^ 2 ≤ w_bound →
    w_bound ≤ 2 * x ^ 2 + log_max_bound_function w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ eL : ℝ, 0 ≤ eL → eL ≤ 1 →
      0 ≤ h * W * w_bound + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ∧
      h * W * w_bound + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ≤ h ^ 2 * x ^ (100 * c₀) ∧
      complex_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (prime_scaled_bound N n M)
          (h * W * w_bound + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
            (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
          (x ^ c₀) h ν (choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ) eL + choose_gal_lift A x * (x ^ c₀) ^ 46 ≤ h ^ 2 * x ^ (100 * c₀) ∧
      (2 : ℝ) ^ choose_gal_lift A x / (64 * n) *
          (complex_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (prime_scaled_bound N n M)
            (h * W * w_bound + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
              (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
            (x ^ c₀) h ν (choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ) eL + choose_gal_lift A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀) := by
  classical
  set d : ℕ := Fintype.card (L ≃ₐ[ℚ] L) with d_finrank
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    have : 0 < d := Fintype.card_pos
    exact_mod_cast this
  set integral_valuation_lift := choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ with h_divisibility_2
  set valuation_comap_is_equiv_valuation_power_discriminant_bounds := log_max_bound_function w₀ ϖ with valuation_power_bounds_5
  have h_nonneg_disc_bound : 0 ≤ valuation_comap_is_equiv_valuation_power_discriminant_bounds := by
    have : 0 ≤ Real.log (max (choose_generator_element w₀ ϖ) 4) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    simp only [valuation_power_bounds_5, log_max_bound_function]
    linarith
  set modular_form_fourier_parity : ℝ := 3 + valuation_comap_is_equiv_valuation_power_discriminant_bounds + |C| + δ with fourier_parity
  set E2 : ℝ := 3000 * d * modular_form_fourier_parity + |integral_valuation_lift| * (4000 * d + 50) + 2 * |integral_valuation_lift| + 3 + (4 * A + 25) with implies_euclidean_plane
  set B : ℝ := |C| / (25 * c₁ ^ 2) with hB
  have h_c_le_k_cubed : 0 ≤ modular_form_fourier_parity := by positivity
  have h_decomposition_8 : modular_form_fourier_parity ≤ E2 := by
    have : modular_form_fourier_parity ≤ 3000 * d * modular_form_fourier_parity := le_mul_of_one_le_left h_c_le_k_cubed (by linarith)
    have := abs_nonneg integral_valuation_lift
    have : 0 ≤ |integral_valuation_lift| * (4000 * d + 50) := by positivity
    linarith
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max (max 32 E2) ((B + 1) ^ 5), ?_⟩
  intro x hx n hn1 hnx N M hN hM hK W implies_sum_bounds inv_decomp_hypotheses h norm_le_one_2 h_aeval_in_set w_bound h_closure_ops h_log_ge_two_2 ν h_nonneg_12 hν eL el_nonneg h_el_le_one
  have hx32 : 32 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_e2_le_x : E2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxB : (B + 1) ^ 5 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hK1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact_mod_cast this
  have padic_val_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have n_le_x_pow : (n : ℝ) ≤ x ^ (9 / 10 : ℝ) := by
    have e : (0.9 : ℝ) = 9 / 10 := by norm_num
    rw [← e]
    exact hnx
  have h_dioph_approx_cond : (n : ℝ) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (9 / 10 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith
  have hKP : ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| :=
    le_trans hK (Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self aQ))
  have hP1 : 1 ≤ x ^ |aQ| := Real.one_le_rpow hx1 (abs_nonneg _)
  have power_inequality_3 : x ^ |aQ| * x ^ 7 ≤ x ^ c₀ :=
    real_pow_add_seven_le_exp hx1 (by linarith [abs_nonneg aQ])
  have hxS : x ≤ x ^ c₀ := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ] : (1 : ℝ) ≤ c₀)
    rwa [Real.rpow_one] at this
  have hS1 : 1 ≤ x ^ c₀ := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
  rw [real_pow_mul_hundred hx0.le]
  set S : ℝ := x ^ c₀ with h_s_def_2
  set P : ℝ := x ^ |aQ| with h_p_def_3
  set K : ℝ := ((N * n * M : ℕ) : ℝ) with h_k_def_2
  have one_le_val : S ^ 50 ≤ h := h_aeval_in_set
  set δ' : ℝ := δ / (1000 * d) with h_delta_prime_bound
  have delta_nonneg : 0 ≤ δ' := by positivity
  have structure_equiv_subst : δ' ≤ δ := div_le_self hδ.le (by linarith)
  have key : |C| * (n : ℝ) ^ 2 ≤ 25 * c₁ ^ 2 * x ^ 2 := by
    have h1 := bound_B_n_sq_le_x_sq hx1 hB0 (by linarith) n_le_x_pow hxB
    have hc : 0 < 25 * c₁ ^ 2 := by positivity
    have e : |C| = 25 * c₁ ^ 2 * B := by
      simp only [hB]
      field_simp
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hc.le
  have h_w_nonneg_2 : 0 ≤ W := by
    have : 0 ≤ K * (c₁ ^ 2 * n / (4 * β₀)) := by positivity
    linarith
  have h_log_pos_6 : 0 ≤ w_bound := le_trans (by positivity) h_closure_ops
  have h_witness_72 := nonneg_log_inequality (by linarith) height_bound_with_discriminant_height_and_lattice_definitions padic_val_ge_one hx1 hβ₀ h_weakly_holomorphic implies_sum_bounds h_closure_ops delta_nonneg key
  have poly_bound_8 := weighted_polynomial_bound (C := C) (by linarith) hKP height_bound_with_discriminant_height_and_lattice_definitions padic_val_ge_one h_dioph_approx_cond h_w_nonneg_2 inv_decomp_hypotheses h_log_pos_6 h_log_ge_two_2 h_nonneg_disc_bound delta_nonneg structure_equiv_subst
  obtain ⟨ha0, imaginary_part_inequality, h_val_inv_bound⟩ := prime_scaled_bound_bounds hK1
  have hY := composite_sieve_inequality_bound (integral_valuation_lift := integral_valuation_lift) (A := A) (eL := eL) moller_column_decomposition padic_val_ge_one h_dioph_approx_cond hx1 hxS power_inequality_3 hP1 ha0 imaginary_part_inequality
    (le_trans h_val_inv_bound hKP) h_witness_72 poly_bound_8 h_c_le_k_cubed norm_le_one_2 h_nonneg_12 hν el_nonneg h_el_le_one hA h_e2_le_x
  have hfin : h * S ^ 50 ≤ h ^ 2 * S ^ 100 := by
    have l1 : h * S ^ 50 ≤ h * S ^ 150 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) height_bound_with_discriminant_height_and_lattice_definitions
    have e : h * S ^ 150 = (h * S ^ 100) * S ^ 50 := by ring
    have choice_q_H_pi_bound : (h * S ^ 100) * S ^ 50 ≤ (h * S ^ 100) * h := mul_le_mul_of_nonneg_left one_le_val (by positivity)
    have e2 : (h * S ^ 100) * h = h ^ 2 * S ^ 100 := by ring
    linarith
  have coeff_bound_7 : h * S ^ 48 ≤ h * S ^ 50 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) height_bound_with_discriminant_height_and_lattice_definitions
  refine ⟨h_witness_72, ?_, by linarith, ?_⟩
  · have l1 : h * (P * x ^ 4) * modular_form_fourier_parity ≤ h * S * S := by
      have poly_bound_4 : P * x ^ 4 ≤ S :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by norm_num)) (by linarith)) power_inequality_3
      exact mul_le_mul (mul_le_mul_of_nonneg_left poly_bound_4 height_bound_with_discriminant_height_and_lattice_definitions) (le_trans h_decomposition_8 (le_trans h_e2_le_x hxS)) h_c_le_k_cubed
        (by positivity)
    have choice_q_H_pi_bound : h * S * S ≤ h * S ^ 50 := by
      have e : h * S * S = h * S ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) height_bound_with_discriminant_height_and_lattice_definitions
    linarith
  · set Y := complex_error_bound d n (prime_scaled_bound N n M) (h * W * w_bound + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x))
      S h ν integral_valuation_lift eL + choose_gal_lift A x * S ^ 46 with h_y_def_4
    have pair_zero_eq_encode_decode_state : 0 ≤ (2 : ℝ) ^ choose_gal_lift A x / (64 * n) := by positivity
    have f1 : (2 : ℝ) ^ choose_gal_lift A x / (64 * n) ≤ S ^ 2 :=
      exponential_over_linear_bound hA hx1 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ]))
        (by linarith) padic_val_ge_one
    rcases le_total Y 0 with log_height_nonneg | log_height_nonneg
    · have l1 : (2 : ℝ) ^ choose_gal_lift A x / (64 * n) * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos pair_zero_eq_encode_decode_state log_height_nonneg
      have choice_q_H_pi_bound : 0 ≤ h ^ 2 * S ^ 100 := by positivity
      linarith
    · have l1 : (2 : ℝ) ^ choose_gal_lift A x / (64 * n) * Y ≤ S ^ 2 * (h * S ^ 48) :=
        mul_le_mul f1 hY log_height_nonneg (by positivity)
      have e : S ^ 2 * (h * S ^ 48) = h * S ^ 50 := by ring
      linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve
