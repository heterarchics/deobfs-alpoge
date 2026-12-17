module
public import Proofs.lattice_encoding_bounds
public import Proofs.product_split_reindex
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.sieve_relation_monotone
public import Proofs.sqrt_log_asymptotic_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.nonempty_existence_refined

open spectral_character_approximation.Base additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_construction_estimates

open Classical

theorem existence_of_refined_bound : ∀ C₀ C residue_norm_map : ℝ, 0 < C₀ → 0 < C → ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∀ K : ℕ,
    ∃ c₀ : ℕ, ∀ (ce : ℕ) (B : ℝ), ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ U β : ℝ) (n κ triangular_number_shifted N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → sieve_bootstrap_existence.sieve_certificate_structure ce c₀ B x sc h → ε = (n : ℝ) ^ (-(2 * C₀ + 8)) → κ = ⌈ε⁻¹ ^ 2⌉₊ →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n →
      x ≤ Θ → Θ ^ c₀ ≤ sc.T → Real.log triangular_number_shifted ≤ residue_norm_map * n * Real.log n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
      weight_structure_sieve_construction_estimates w sc h η β n (Fin κ) q q₁ (fun α => masked_matrix_lattice_encoding_matrix_bounds η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log triangular_number_shifted + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-(max A 0)))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0 →
    Nonempty (weight_structure_sieve_construction_estimates w sc h η β n (Fin κ × Fin N) q q₁
        (indexed_masked_matrix η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (index_triple_type_lattice_encoding_matrix_bounds κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (index_triple_type_lattice_encoding_matrix_bounds κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (index_triple_type_lattice_encoding_matrix_bounds κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  intro C₀ C residue_norm_map hC₀ hC
  refine ⟨spectral_character_approximation.Base.threshold_cost_bounds.cost_times_bound_plus_sqrt_sq C₀ C residue_norm_map, spectral_character_approximation.Base.threshold_cost_bounds.cost_expr_positivity hC₀ hC, ?_⟩
  intro ϑ A h_threshold_pos K
  refine ⟨spectral_character_approximation.Base.threshold_cost_bounds.scaled_natural_bound C₀ K, ?_⟩
  intro ce B
  refine ⟨spectral_character_approximation.Base.threshold_cost_bounds.large_threshold_threshold_cost_bounds C₀ C residue_norm_map ϑ B, ?_⟩
  intro x w sc h η ε Θ U β n κ triangular_number_shifted N q q₁ _ _ hx hS hε hκ hxn hnx _ _ h_x_le_theta h_scaled_bound_le_threshold term_cyqaoq _ _ hN1 hN2 h_scaled_bound_8 I
  have H : spectral_character_approximation.Base.threshold_cost_bounds.main_hypothesis_bundle_threshold_cost_bounds C₀ C residue_norm_map ϑ B K ce x sc h ε Θ n κ triangular_number_shifted N :=
    spectral_character_approximation.Base.threshold_cost_bounds.assemble_main_hypotheses hC₀ hC h_threshold_pos hx hS hε hκ hxn hnx h_x_le_theta h_scaled_bound_le_threshold term_cyqaoq hN1 hN2 h_scaled_bound_8
  have h_continuous_bound : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = (κ : ℝ) * (n + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hM : ((Fintype.card (index_triple_type_lattice_encoding_matrix_bounds κ N n) : ℕ) : ℝ) = (κ : ℝ) * N * (n + 1) := by
    simp [index_triple_type_lattice_encoding_matrix_bounds, Fintype.card_prod, Fintype.card_fin]
  rw [h_continuous_bound] at I
  rw [hM]
  have hδ : 0 ≤ Θ ^ (-(max A 0)) := Real.rpow_nonneg (by linarith [H.Theta_at_least_one]) _
  have hδ₁ : 0 ≤ (C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9) / Real.sqrt ((κ : ℝ) * (n + 1)) :=
    div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC.le (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg hC.le H.sc9_nonneg)) (Real.sqrt_nonneg _)
  have valuation_compat : (Θ ^ K) ^ 2 ≤ (N : ℝ) := by rw [← pow_mul, mul_comm]; exact hN2
  obtain ⟨I₁, -⟩ := spectral_character_approximation.sieve_construction_estimates.weight_structure_sieve_construction_estimates.nsmul_2 H.property_holds_main_hypothesis_bundle N hN1 H.theta_K_power_le_T H.N_le_T H.log_sum_le_T_sq_div_billion valuation_compat H.sum_exceeds_one hδ hδ₁ I
  obtain ⟨I₂, -⟩ := spectral_character_approximation.Base.weight_structure_sieve_construction_estimates.mono I₁ H.log_product_le_pow H.sqrt_power_bound H.bound_N_times_T_inv H.sqrt_sum_bound_by_sqrt_product le_rfl le_rfl
    (H.theta_neg_max_le_x_neg_A A) H.poly_sqrt_over_sqrt_le_power H.two_N_le_T_one_hundredth H.zero_le_T_neg_half
  exact ⟨I₂⟩

end spectral_character_approximation.Base.nonempty_existence_refined
