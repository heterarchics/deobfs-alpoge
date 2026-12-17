module

public import Proofs.weight_sieve_construction
public import Proofs.zeta_approx_solution
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

open Classical

theorem existence_of_threshold_and_constant (hH : uniform_nonempty_property) : ∃ (h_threshold : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (n m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (N' eq eq₂ : ℕ) (q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ₀ × Fin (r + 1) → grid_function_type)
      (D R o ν e U δ δ₁ cost_structure h_cost em : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → sc.n = n → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    Θ ^ 25 ≤ N' → (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → N' * D ≤ h * sc.T / 2 → (m : ℝ) ≤ n → 0 < η → η ≤ 1 / 10000 →
    (∀ α, (a α).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η)) → (∀ α, (b α).valid_encoding_structure_conditional_midpoint_protocol r k₀ ⌈Real.log 2 / η⌉) → k₀ ≤ 0 →
    c * Real.log (h * sc.T) ≤ n → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq₂ → η ≤ (eq * Real.log 2) ^ (-3 : ℝ) →
    Real.exp (-(k₀ * η)) ≤ Θ → ((2 : ℝ) ^ eq₂) * sc.T ^ 10 ≤ 2 ^ eq → (q₃ : ℝ) * sc.T ^ 10 ≤ 2 ^ eq₂ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q₃ → eq * Real.log 2 ≤ Θ → 1 ≤ R → R ≤ Θ → Nonempty σ₀ → (r : ℝ) ≤ sc.n → cost_structure = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ D → D ≤ h * sc.T →
    0 ≤ e → e ≤ 1 / 2 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_cost → h_cost ≤ sc.T ^ (1 / 100 : ℝ) →
    filtering_conditions w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure h_cost
      em →
    Nonempty (solution_data_structure_sieve_construction_estimates w sc h η ((σ₀ × Fin (r + 1)) × Fin N') (2 ^ eq₂) q₃ (fun α => subtract_threshold_sieve_construction_estimates (a α.1) (1 / 2))
      (fun α => b α.1) 0 (1 / 2)
      (N' * (D - h * (∑ α, grid_function_type.wt (cap_at_threshold (a α) (1 / 2)) η m 0 (log_threshold_exponent η)) * (eq * Real.log 2)) +
        C * h * Fintype.card (σ₀ × Fin (r + 1)) * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N') (Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card ((σ₀ × Fin N') × Fin (r + 1))))
      (C * e + zmod_equidistribution_main.sieve_decay_power sc 9) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T) (C * δ + zmod_equidistribution_main.sieve_decay_power sc 9)
      (δ₁ + zmod_equidistribution_main.sieve_decay_power sc 9) cost_structure (C * N' * (h_cost + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨h_threshold, C, hC, hc⟩ := existence_of_constant_and_solution hH
  refine ⟨h_threshold, C, hC, fun ce hce => ?_⟩
  obtain ⟨c, hc'⟩ := hc ce hce
  refine ⟨c, ?_⟩
  intro Θ B x w sc h η n m r σ₀ _ _ N' eq eq₂ q₃ _ k₀ a b D R o ν e U δ δ₁ cost_structure h_cost em
    height_zero_one_bound_2 h_height_bound_12 sum_ne_zero h_weighted_sum_in_core h_log_bound_13 h_lv_zero_six h_19 weight_lt_pow8 pow_frac_le_self eval_sum_result hd_one_one h12 h13 one_minus_s_sq h_pow_le_6 pow_k_eq_16 apply_bound_lemma one_le_pow_eighteen u_pow_pos h_pow_le_pow_48
    h21 blocks_eq h23 h_sq_le_pow4 linear_bound_sq h_pos_anti h_exp_lower_bound_2 h_is_integral_12 hundred_q_pow_le t_pow_bound_2 h31 h32 h_inter_prop im_lower_bound_relaxation h_iterate_product_bound_2 h_radical_pos h_fact_dvd h_pow_mono_2 s
  have hcard : (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) =
      Fintype.card ((σ₀ × Fin (r + 1)) × Fin N') := by
    simp only [Fintype.card_prod]
    push_cast
    ring
  rw [hcard]
  exact hc' Θ B x w sc h η n m r (σ₀ × Fin (r + 1)) N' eq eq₂ q₃ k₀ a b D R o ν e U δ δ₁ cost_structure h_cost em
    ⟨height_zero_one_bound_2, h_height_bound_12, sum_ne_zero, h_weighted_sum_in_core, h_log_bound_13, h_lv_zero_six, h_19, weight_lt_pow8, pow_frac_le_self, eval_sum_result, hd_one_one, h12, h13, one_minus_s_sq, h_pow_le_6, pow_k_eq_16, apply_bound_lemma, one_le_pow_eighteen, u_pow_pos, h_pow_le_pow_48, h21, blocks_eq,
      ⟨(h23.some, 0)⟩, h_sq_le_pow4, linear_bound_sq, h_pos_anti, h_exp_lower_bound_2, h_is_integral_12, hundred_q_pow_le, t_pow_bound_2, h31, h32, h_inter_prop, im_lower_bound_relaxation, h_iterate_product_bound_2, h_radical_pos, h_fact_dvd, h_pow_mono_2⟩ s

end spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly
