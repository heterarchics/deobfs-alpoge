module
public import Proofs.field_approximation_condition
public import Proofs.additive_sieve_product_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_existence

theorem main_diophantine_approximation_existence {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)
    (ω : prime_weight_structure) {tau_membership_condition m : ℕ} {T η : ℝ} {K bounded_prime_existence h_b_le_power dc_condition W w_nat_param : ℕ} (hT : 200 ≤ T) (hA1 : 1 ≤ bounded_prime_existence)
    (hAB : 4 * (bounded_prime_existence + 1) ≤ h_b_le_power) (h_free_eval : bounded_prime_existence ≤ w_nat_param) (hBg : 1 ≤ dc_condition) (hm : 1 ≤ m)
    (h_comp_diff : ω.bounded_support_step tau_membership_condition (2 * tau_membership_condition)) (log_height_bound_13 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (tau_membership_condition : ℝ)) ≤ T)
    (h_log_nonneg_14 : Real.log (2 * (tau_membership_condition : ℝ)) ≤ T) (hΛ : T ^ ((dc_condition + bounded_prime_existence) * 20) ≤ ω.Λ) (h_cc_nonzero : 0 < η)
    (h_eta_le : η ≤ 1 / 50) (opaque_proposition_trivial_proof_2 : (K : ℝ) ≤ T) (exp_bound_3 : Real.exp (K * η) ≤ T) (hYW : T ^ W ≤ (tau_membership_condition : ℝ))
    (h_w_component_2 : T ^ W ≤ ω.Λ) (volume_real_thin_eq : w.field_approximation_condition_field_sieve_construction ω tau_membership_condition (T ^ w_nat_param)⁻¹) (supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ T) :
    ∃ (sc sc₁ : sieve_parameter_context) (g : Parameters), sc.ω = ω ∧ sc.n = 2 * m ∧ sc.T = T ∧ sc.e = (T ^ bounded_prime_existence)⁻¹ ∧
      sc.τ = (T ^ h_b_le_power)⁻¹ ∧ sc.G = T ^ dc_condition ∧ sc.lo = tau_membership_condition ∧ sc.Y = 2 * tau_membership_condition ∧
      sc₁.ω = ω ∧ sc₁.n = 1 ∧ sc₁.T = T ∧ sc₁.e = (T ^ bounded_prime_existence)⁻¹ ∧ sc₁.τ = (T ^ h_b_le_power)⁻¹ ∧ sc₁.G = T ^ dc_condition ∧
      sc₁.lo = tau_membership_condition ∧ sc₁.Y = 2 * tau_membership_condition ∧ g.β = T ^ h_b_le_power ∧ g.η = η ∧ g.K = K ∧
      (∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_b_le_power → (T ^ h_b_le_power * T₀) ^ j ≤ T ^ W →
        (T ^ w_nat_param)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.scaled_approximation_condition_field_sieve_construction j sc g T₀) ∧
      ∀ j : ℕ, j ≤ bounded_prime_existence → (T ^ h_b_le_power * T) ^ j ≤ T ^ W → w.full_approximation_property_field_sieve_construction j sc g := by
  have analytic_approx_3 : 1 ≤ T := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have h_t_upper_bound : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ analytic_approx_3 h
  have h_t_pos_2 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos valuation_subring_integral n
  have h_one_le_t : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := h_t_upper_bound 1 n h; rwa [pow_one] at this
  have h_ideal_gen_prop : T ≤ T ^ dc_condition := h_one_le_t dc_condition hBg
  have h_ramification_tower : (T ^ bounded_prime_existence)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ valuation_subring_integral (h_one_le_t bounded_prime_existence hA1)
  have h_loc_component : (T ^ h_b_le_power)⁻¹ ≤ ((T ^ bounded_prime_existence)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (h_t_pos_2 _) (h_t_upper_bound _ _ (by omega))
  have h_pow_le_omega : (T ^ dc_condition / (T ^ bounded_prime_existence)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact hΛ
  obtain ⟨sc, h_sieve_context, h_divided_power_eq, sieve_cond, sieve_remaining, h_sieve_prop, h_eval_poly_equiv, sieve_witness, h_last_16⟩ := sieve_context_existence ω h_comp_diff (by omega)
    log_height_bound_13 (by linarith) h_ideal_gen_prop (inv_pos.2 (h_t_pos_2 bounded_prime_existence)) h_ramification_tower (inv_pos.2 (h_t_pos_2 h_b_le_power)) h_loc_component h_pow_le_omega
  obtain ⟨sc₁, one_minus_omega_ne, one_mem_n, h_one_in_sup, h_aeval_invariance, fderiv_bound, h_one_minus_nonzero, h_sieve_component, x0_lower_bound⟩ := sieve_context_existence ω h_comp_diff le_rfl
    (by rw [Nat.cast_one, one_mul]; exact h_log_nonneg_14) (by linarith) h_ideal_gen_prop (inv_pos.2 (h_t_pos_2 bounded_prime_existence)) h_ramification_tower
    (inv_pos.2 (h_t_pos_2 h_b_le_power)) h_loc_component h_pow_le_omega
  obtain ⟨g, deriv_adjoin, h_remainder_14, h_le_add⟩ : ∃ g : Parameters, g.β = T ^ h_b_le_power ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ h_b_le_power, η, K, h_t_pos_2 h_b_le_power, h_cc_nonzero, h_eta_le⟩, rfl, rfl, rfl⟩
  have snd_3 : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_b_le_power → (T ^ h_b_le_power * T₀) ^ j ≤ T ^ W →
      (T ^ w_nat_param)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.scaled_approximation_condition_field_sieve_construction j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    have h_log_height_bound_2 := main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w h4 volume_real_thin_eq
    refine ⟨?_, ?_, supported_by_k_3.trans h1⟩
    · unfold field_setup
      rw [h_le_add, h_remainder_14, deriv_adjoin, sieve_witness, h_sieve_context, h_last_16, Nat.floor_natCast]
      exact ⟨opaque_proposition_trivial_proof_2.trans h1, exp_bound_3.trans h1, h2, h3.trans hYW, h3.trans h_w_component_2, rfl, h_log_height_bound_2.1, le_rfl⟩
    · rw [h_sieve_context, sieve_witness, Nat.floor_natCast]; exact h_log_height_bound_2
  refine ⟨sc, sc₁, g, h_sieve_context, h_divided_power_eq, sieve_cond, sieve_remaining, h_sieve_prop, h_eval_poly_equiv, sieve_witness, h_last_16, one_minus_omega_ne, one_mem_n, h_one_in_sup, h_aeval_invariance, fderiv_bound, h_one_minus_nonzero,
    h_sieve_component, x0_lower_bound, deriv_adjoin, h_remainder_14, h_le_add, snd_3, fun j hj h3 => ?_⟩
  have hwl : w.scaled_approximation_condition_field_sieve_construction j sc g sc.T := by
    rw [sieve_cond]
    exact snd_3 j T le_rfl (h_t_upper_bound _ _ (by omega)) h3 (inv_anti₀ (h_t_pos_2 j) (h_t_upper_bound _ _ (by omega)))
  refine ⟨⟨⟨?_, ?_⟩, hwl.1⟩, hwl⟩
  · rw [sieve_remaining, sieve_cond]; exact inv_anti₀ (h_t_pos_2 j) (h_t_upper_bound _ _ hj)
  · rw [deriv_adjoin, h_sieve_prop]

end additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_existence
