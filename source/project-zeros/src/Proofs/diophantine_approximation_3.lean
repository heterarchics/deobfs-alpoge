module
public import Proofs.field_approximation_sieve
public import Proofs.sieve_product_bounds

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_existence

theorem main_diophantine_approximation_existence {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)
    (ω : prime_weight_structure) {tau_membership_condition m : ℕ} {T η : ℝ} {K local_solvability_and_orthogonality h_b_le_power derivation_wronskian_galois_invariance W w_nat_param : ℕ} (hT : 200 ≤ T) (hA1 : 1 ≤ local_solvability_and_orthogonality)
    (hAB : 4 * (local_solvability_and_orthogonality + 1) ≤ h_b_le_power) (h_free_eval : local_solvability_and_orthogonality ≤ w_nat_param) (hBg : 1 ≤ derivation_wronskian_galois_invariance) (hm : 1 ≤ m)
    (h_comp_diff : ω.bounded_support_step tau_membership_condition (2 * tau_membership_condition)) (log_height_bound_9 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (tau_membership_condition : ℝ)) ≤ T)
    (h_log_nonneg_26 : Real.log (2 * (tau_membership_condition : ℝ)) ≤ T) (hΛ : T ^ ((derivation_wronskian_galois_invariance + local_solvability_and_orthogonality) * 20) ≤ ω.Λ) (h_cc_nonzero : 0 < η)
    (h_eta_le : η ≤ 1 / 50) (opaque_proposition_trivial_proof : (K : ℝ) ≤ T) (exp_bound_4 : Real.exp (K * η) ≤ T) (hYW : T ^ W ≤ (tau_membership_condition : ℝ))
    (h_w_component : T ^ W ≤ ω.Λ) (volume_real_thin_eq : w.field_approximation_condition_field_sieve_construction ω tau_membership_condition (T ^ w_nat_param)⁻¹) (supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ T) :
    ∃ (sc sc₁ : sieve_parameter_context) (g : Parameters), sc.ω = ω ∧ sc.n = 2 * m ∧ sc.T = T ∧ sc.e = (T ^ local_solvability_and_orthogonality)⁻¹ ∧
      sc.τ = (T ^ h_b_le_power)⁻¹ ∧ sc.G = T ^ derivation_wronskian_galois_invariance ∧ sc.lo = tau_membership_condition ∧ sc.Y = 2 * tau_membership_condition ∧
      sc₁.ω = ω ∧ sc₁.n = 1 ∧ sc₁.T = T ∧ sc₁.e = (T ^ local_solvability_and_orthogonality)⁻¹ ∧ sc₁.τ = (T ^ h_b_le_power)⁻¹ ∧ sc₁.G = T ^ derivation_wronskian_galois_invariance ∧
      sc₁.lo = tau_membership_condition ∧ sc₁.Y = 2 * tau_membership_condition ∧ g.β = T ^ h_b_le_power ∧ g.η = η ∧ g.K = K ∧
      (∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_b_le_power → (T ^ h_b_le_power * T₀) ^ j ≤ T ^ W →
        (T ^ w_nat_param)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.scaled_approximation_condition_field_sieve_construction j sc g T₀) ∧
      ∀ j : ℕ, j ≤ local_solvability_and_orthogonality → (T ^ h_b_le_power * T) ^ j ≤ T ^ W → w.full_approximation_property_field_sieve_construction j sc g := by
  have analytic_approx : 1 ≤ T := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have h_t_upper_bound : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ analytic_approx h
  have h_t_pos_2 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos valuation_subring_integral n
  have h_one_le_t : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := h_t_upper_bound 1 n h; rwa [pow_one] at this
  have h_ideal_gen_prop : T ≤ T ^ derivation_wronskian_galois_invariance := h_one_le_t derivation_wronskian_galois_invariance hBg
  have h_ramification_tower : (T ^ local_solvability_and_orthogonality)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ valuation_subring_integral (h_one_le_t local_solvability_and_orthogonality hA1)
  have h_loc_component : (T ^ h_b_le_power)⁻¹ ≤ ((T ^ local_solvability_and_orthogonality)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (h_t_pos_2 _) (h_t_upper_bound _ _ (by omega))
  have h_pow_le_omega : (T ^ derivation_wronskian_galois_invariance / (T ^ local_solvability_and_orthogonality)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact hΛ
  obtain ⟨sc, h_sieve_context, h_divided_power_eq, sieve_cond, sieve_remaining, h_sieve_prop, h_eval_poly_equiv, sieve_witness, h_last_12⟩ := sieve_context_existence ω h_comp_diff (by omega)
    log_height_bound_9 (by linarith) h_ideal_gen_prop (inv_pos.2 (h_t_pos_2 local_solvability_and_orthogonality)) h_ramification_tower (inv_pos.2 (h_t_pos_2 h_b_le_power)) h_loc_component h_pow_le_omega
  obtain ⟨sc₁, one_minus_omega_ne, one_mem_n, h_one_in_sup, h_aeval_invariance, fderiv_bound, h_one_minus_nonzero, h_sieve_component, x0_lower_bound⟩ := sieve_context_existence ω h_comp_diff le_rfl
    (by rw [Nat.cast_one, one_mul]; exact h_log_nonneg_26) (by linarith) h_ideal_gen_prop (inv_pos.2 (h_t_pos_2 local_solvability_and_orthogonality)) h_ramification_tower
    (inv_pos.2 (h_t_pos_2 h_b_le_power)) h_loc_component h_pow_le_omega
  obtain ⟨g, deriv_adjoin, h_remainder_9, h_le_add⟩ : ∃ g : Parameters, g.β = T ^ h_b_le_power ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ h_b_le_power, η, K, h_t_pos_2 h_b_le_power, h_cc_nonzero, h_eta_le⟩, rfl, rfl, rfl⟩
  have snd_2 : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_b_le_power → (T ^ h_b_le_power * T₀) ^ j ≤ T ^ W →
      (T ^ w_nat_param)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.scaled_approximation_condition_field_sieve_construction j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    have h_log_height_bound := main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w h4 volume_real_thin_eq
    refine ⟨?_, ?_, supported_by_k_3.trans h1⟩
    · unfold integral_section_main
      rw [h_le_add, h_remainder_9, deriv_adjoin, sieve_witness, h_sieve_context, h_last_12, Nat.floor_natCast]
      exact ⟨opaque_proposition_trivial_proof.trans h1, exp_bound_4.trans h1, h2, h3.trans hYW, h3.trans h_w_component, rfl, h_log_height_bound.1, le_rfl⟩
    · rw [h_sieve_context, sieve_witness, Nat.floor_natCast]; exact h_log_height_bound
  refine ⟨sc, sc₁, g, h_sieve_context, h_divided_power_eq, sieve_cond, sieve_remaining, h_sieve_prop, h_eval_poly_equiv, sieve_witness, h_last_12, one_minus_omega_ne, one_mem_n, h_one_in_sup, h_aeval_invariance, fderiv_bound, h_one_minus_nonzero,
    h_sieve_component, x0_lower_bound, deriv_adjoin, h_remainder_9, h_le_add, snd_2, fun j hj h3 => ?_⟩
  have hwl : w.scaled_approximation_condition_field_sieve_construction j sc g sc.T := by
    rw [sieve_cond]
    exact snd_2 j T le_rfl (h_t_upper_bound _ _ (by omega)) h3 (inv_anti₀ (h_t_pos_2 j) (h_t_upper_bound _ _ (by omega)))
  refine ⟨⟨⟨?_, ?_⟩, hwl.1⟩, hwl⟩
  · rw [sieve_remaining, sieve_cond]; exact inv_anti₀ (h_t_pos_2 j) (h_t_upper_bound _ _ hj)
  · rw [deriv_adjoin, h_sieve_prop]

end additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_existence
