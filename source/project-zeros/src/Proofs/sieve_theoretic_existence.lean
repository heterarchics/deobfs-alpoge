module
public import Proofs.lattice_encoding_bounds
public import Proofs.clipping_lemma
public import Proofs.main_lattice_threshold
public import Proofs.shift_bijectivity_sieve
public import Proofs.lattice_reduction_bounds
public import Proofs.sieve_relation_monotone
public import Proofs.free_lattice_independence
public import Proofs.predicate_height_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

theorem base_main_existence (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ algebraic_height_bounds_3 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context)
    (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N], ∀ hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R,
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), bounded_injective_encoding algebraic_height_bounds_3 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (is_norm_on_R2 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc Q ((masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η),
          Le (shift_encoding_mod_q 𝓔 N Q) (approximation_data_field_sieve_construction.smul (m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R)
            (δ * Real.sqrt (Fintype.card (is_norm_on_R2 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * sc.T ^ cs ≤ N →
          ((algebraic_height_bounds_3 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_indicator_sieve_approximation_main_theorems hS.extract_lattice_config kl kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
          Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) e₁) →
      valuation_ordering_property (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) S Λ e → shift_invariance_bounds (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) R' D o →
      zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (scaled_masked_matrix η m α.2).iterative_join h η) (scaled_pushforward_modulus (w := w) 𝓔 N (base_height_threshold h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + zmod_equidistribution_main.sieve_decay_power sc 9) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * sc.T ^ cs ≤ N →
          ((algebraic_height_bounds_3 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_indicator_sieve_approximation_main_theorems hS.extract_lattice_config kl kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
            Le zmod_shift_add (scaled_pushforward_modulus (w := w) 𝓔 N (base_height_threshold h) R) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (e₁ + zmod_equidistribution_main.sieve_decay_power sc 9)) ∧
        valuation_ordering_property (scaled_pushforward_modulus (w := w) 𝓔 N (base_height_threshold h) R) S (Λ + 2) (e + zmod_equidistribution_main.sieve_decay_power sc 9) ∧
        shift_invariance_bounds (scaled_pushforward_modulus (w := w) 𝓔 N (base_height_threshold h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨a₀, hA⟩ := lattice_sieve_existence.main_lattice_theorem hH
  obtain ⟨u₀, hU⟩ := lattice_sieve_existence.main_sieve_existence_lattice_sieve_existence hH
  obtain ⟨r₀, h_integral⟩ := lattice_sieve_existence.main_lattice_reduction hH
  refine ⟨max a₀ (max u₀ r₀), fun ce hce algebraic_height_bounds_3 cs => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA ce (le_of_max_le_left hce) algebraic_height_bounds_3 cs
  obtain ⟨C₂, c₂, h₂⟩ := hU ce (le_of_max_le_left (le_of_max_le_right hce)) algebraic_height_bounds_3 cs
  obtain ⟨C₃, c₃, h₃⟩ := h_integral ce (le_of_max_le_right (le_of_max_le_right hce)) algebraic_height_bounds_3 cs
  refine ⟨max C₁ (max C₂ C₃), max c₁ (max c₂ c₃), ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS 𝓔 hE U δ e₁ S Λ e R' D o H1 H2 ideal_generation_bounds bounded_degree_and_evaluation_matrix minimal_prime_bounds height_bounds_and_monotonicity valuation_uniqueness_discriminant_bound galois_module_rank_bound height_one_spectrum_bound finite_value_set_bound algebraic_integer_divisibility_and_poly_bounds ring_hom_mapping_and_number_field_embeddings
    valuation_subring_integrality_3 coefficient_bound_arithmetic_2 field_tower_bounds term_lfyrzj h_val_subring_integrality h_tower_bound field_tower_arg
  have hx : 0 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by omega) (hS.h_dim_ge_two.trans hS.transcendental_adjoin_dedekind_finite.n_le_two_en)
    have h3 : ((1 : ℕ) : ℝ) < x := Nat.lt_ceil.1 h2
    norm_num at h3
    linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) hS.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.hundred_le_Theta
  have hpre : (0 : ℝ) ≤ (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 := by positivity
  have h_bound_99 : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * (h * sc.T) ^ c' ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    fun c' hc' => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_t hc') hpre) H1
  have h_power_of_two : ∀ c' : ℕ, ∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) →
      (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * (h * sc.T) ^ c' ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q →
      Real.log Q ≤ U →
      ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc Q ((masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η),
        Le (shift_encoding_mod_q 𝓔 N Q) (approximation_data_field_sieve_construction.smul (m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R)
          (δ * Real.sqrt (Fintype.card (is_norm_on_R2 κ m))) := by
    intro c' Q _ hk _ hlo bound_monotone_exponent J
    have hQ : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    refine term_lfyrzj Q hk (le_trans H1 ?_) hlo bound_monotone_exponent J
    rw [← Real.exp_log hQ]
    exact Real.exp_le_exp.2 hlo
  have hS₁ := hS.mono hx (C' := C₁) (c' := c₁) (le_max_left _ _) (le_max_left _ _)
  have hS₂ := hS.mono hx (C' := C₂) (c' := c₂) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
  have h_product_condition := hS.mono hx (C' := C₃) (c' := c₃) ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  have A := h₁ B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS₁ 𝓔 hE U δ e₁ S Λ e R' D o
    (h_bound_99 c₁ (le_max_left _ _)) H2 ideal_generation_bounds bounded_degree_and_evaluation_matrix minimal_prime_bounds height_bounds_and_monotonicity valuation_uniqueness_discriminant_bound galois_module_rank_bound height_one_spectrum_bound finite_value_set_bound algebraic_integer_divisibility_and_poly_bounds ring_hom_mapping_and_number_field_embeddings valuation_subring_integrality_3 coefficient_bound_arithmetic_2 field_tower_bounds (h_power_of_two c₁) h_val_subring_integrality h_tower_bound field_tower_arg
  have le_pow_two := h₂ B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS₂ 𝓔 hE U δ e₁ S Λ e R' D o
    (h_bound_99 c₂ ((le_max_left _ _).trans (le_max_right _ _))) H2 ideal_generation_bounds bounded_degree_and_evaluation_matrix minimal_prime_bounds height_bounds_and_monotonicity valuation_uniqueness_discriminant_bound galois_module_rank_bound height_one_spectrum_bound finite_value_set_bound algebraic_integer_divisibility_and_poly_bounds ring_hom_mapping_and_number_field_embeddings valuation_subring_integrality_3 coefficient_bound_arithmetic_2 field_tower_bounds
    (h_power_of_two c₂) h_val_subring_integrality h_tower_bound field_tower_arg
  have transfer_relation_at_N := h₃ B x w sc h η ε Θ m κ kl uniform_zero_bound N R h_product_condition 𝓔 hE U δ e₁ S Λ e R' D o
    (h_bound_99 c₃ ((le_max_right _ _).trans (le_max_right _ _))) H2 ideal_generation_bounds bounded_degree_and_evaluation_matrix minimal_prime_bounds height_bounds_and_monotonicity valuation_uniqueness_discriminant_bound galois_module_rank_bound height_one_spectrum_bound finite_value_set_bound algebraic_integer_divisibility_and_poly_bounds ring_hom_mapping_and_number_field_embeddings valuation_subring_integrality_3 coefficient_bound_arithmetic_2 field_tower_bounds
    (h_power_of_two c₃) h_val_subring_integrality h_tower_bound field_tower_arg
  refine ⟨?_, le_pow_two, transfer_relation_at_N.1, ?_⟩
  · intro Q _ hQ nonvanishing_log_representation J
    refine le_monotone_in_delta (A Q hQ nonvanishing_log_representation J) ?_
    have hC : ((C₁ : ℕ) : ℝ) ≤ ((max C₁ (max C₂ C₃) : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left _ _)
    have := mul_le_mul_of_nonneg_right hC ring_hom_mapping_and_number_field_embeddings
    gcongr
  · refine predicate_monotone_upper_predicate_height_bounds transfer_relation_at_N.2 ?_ ?_ le_rfl
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)

end spectral_character_approximation.Base
