module

public import Proofs.fin_power_split_equiv
public import Proofs.siegel_lemma_variant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools

theorem condition_hS_monotone_upper_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (u_le_u_sq : U' ≤ U)
    (hS : zeta_root_condition w sc h η m k₀ k₁ lo U zc) : zeta_root_condition w sc h η m k₀ k₁ lo U' zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ a b => h1 Q a (b.trans u_le_u_sq), fun q _ a b => h2 q a (b.trans u_le_u_sq)⟩

theorem main_iterative_decoupling_estimate : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {D R o ε S S₁ radius_val : ℝ} (e j h₀ : ℕ),
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    zc ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ S₁ →
    2 ^ h₀ * (10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1)) ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → 2 ^ h₀ * R ≤ S₁ / 16 →
    2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 →
    e * Real.log 2 + (30 * h₀ + 60) * Real.log sc.T ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + (c + 30) * Real.log sc.T ≤ U - (30 * h₀ + 5) * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + radius_val) ≤ S₁ / 8 →
    sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 → 2 * j * h₀ ≤ e →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η (binary_threshold_indicator h₀ P) (fun _ => 2 ^ (e - 2 * j * h₀)) (2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
          (2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + radius_val))
          (2 ^ h₀ * (o + 70 * radius_val))
          (2 ^ h₀ * (ε + 4 * o₁ sc) + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (binary_threshold_indicator h₀ P)) s'.y lo (U - (30 * h₀ + 5) * Real.log sc.T)
            (2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + zmod_equidistribution_main.sieve_decay_level3 sc) := by
  obtain ⟨c₁, hI⟩ := main_descent_step_sieve_parity_and_spectral_tools
  obtain ⟨c₂, h_has_fderiv_2⟩ := siegel_lemma_variant_sieve_parity_and_spectral_tools
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ radius_val e j h₀ hT he hS hP hh hη hk coeff_complex_height_bound hz_mem coordinate_satisfies_H h_case h_matrix_eq
    imag_lower_bound hsq c6_norm_bound hR hD hU hUT hlo h_eval_vanishes hcard h_proper_analytic_28 h_r_le_8d hj1 hj2 h_intro_57 s
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have house_pow_le_pow_house : ∀ c' ≤ max c₁ c₂, sc.e ≤ (sc.T ^ c')⁻¹ := fun c' hc' =>
    he.trans (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ analytic_approx hc'))
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_star_proj : 0 ≤ (h₀ : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_log_abs_norm
  have h_log_two_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm1 : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have exponential_inverse_for_level_two : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have h_lo_le_one : lo + (c₁ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right hm1 h_log_abs_norm]
  have h_beta_sq_le_lo : lo + (c₂ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right exponential_inverse_for_level_two h_log_abs_norm]
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_log_inverse_eq : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) = ((e - 2 * j * h₀ : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_approx_3 : ((e - 2 * j * h₀ : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e (2 * j * h₀)
  have hlq : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rw [h_log_inverse_eq]; exact mul_le_mul_of_nonneg_right h_approx_3 h_log_two_nonneg
  obtain ⟨s₁, hA₁⟩ := hI e j h₀ hT (house_pow_le_pow_house c₁ (le_max_left _ _)) hS hP coeff_complex_height_bound hz_mem coordinate_satisfies_H h_case h_matrix_eq imag_lower_bound hsq c6_norm_bound hR hD
    (by linarith) h_lo_le_one h_eval_vanishes hcard h_proper_analytic_28 h_r_le_8d hj1 hj2 h_intro_57 s
  have h2p : (0 : ℝ) < 2 ^ h₀ := by positivity
  have h_card_sum : (2 : ℝ) ^ h₀ ≤ 2 ^ (h₀ + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have card_times_z_bound : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc] at h_case ⊢; exact (mul_le_mul_of_nonneg_right h_card_sum hcz).trans h_case
  have h_inv_in_s : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ := by
    rw [mul_assoc] at imag_lower_bound ⊢; exact (mul_le_mul_of_nonneg_right h_card_sum hcz).trans imag_lower_bound
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := h_matrix_eq.h_height_lower_bound_2
  have hδr : radius_val ≤ 1 := h_matrix_eq.delta_le_one_3
  have log_s1_nonneg_2 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_sqrt_pos : 0 ≤ Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) log_s1_nonneg_2
  have hRh : 2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + radius_val) ≤ S₁ / 2 := by
    linarith
  have h_derivative_extension : 2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 10 := by
    have : (0 : ℝ) ≤ S := by linarith [h_matrix_eq.s_lower_bound_2]
    linarith
  have hSup := condition_hS_monotone_upper_bound (show U - 30 * h₀ * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T by
    have : (0 : ℝ) ≤ 30 * h₀ * Real.log sc.T := by positivity
    linarith) hS
  obtain ⟨s₂, -, hA₂⟩ := h_has_fderiv_2 (q := fun _ => 2 ^ (e - 2 * j * h₀)) (U := U - 30 * h₀ * Real.log sc.T) hT
    (house_pow_le_pow_house c₂ (le_max_right _ _)) hSup hP hh hη hk (fun _ => coeff_complex_height_bound) (fun _ => hlq.trans hz_mem) coordinate_satisfies_H card_times_z_bound h_matrix_eq hRh h_inv_in_s
    h_derivative_extension (fun _ => by nlinarith) h_beta_sq_le_lo h_eval_vanishes hcard (by linarith) (by nlinarith) s₁
  refine ⟨s₂, fun δ hδ => ?_⟩
  have key := hA₂ _ (hA₁ δ hδ)
  have e1 : U - 30 * h₀ * Real.log sc.T - 5 * Real.log sc.T = U - (30 * h₀ + 5) * Real.log sc.T := by ring
  have e2 : 2 * (2 ^ h₀ * (δ + 4 * o₁ sc)) + zmod_equidistribution_main.sieve_decay_level3 sc = 2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + zmod_equidistribution_main.sieve_decay_level3 sc := by
    ring
  rw [e1, e2] at key
  exact key

end spectral_character_approximation.main_sieve_estimate
