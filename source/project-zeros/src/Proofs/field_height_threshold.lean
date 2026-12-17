module

public import Proofs.sieve_weighted_bounds
public import Proofs.sieve_weight_lower_bound_2
public import Proofs.index_restriction_decomposition
public import Proofs.large_param_existence_2
public import Proofs.flat_function_bounds
public import Proofs.exponential_threshold_energy
public import Proofs.evaluation_indicator_bilinear_bound
public import Proofs.discrepancy_bound
public import Proofs.sqrt_sum_cauchy_schwarz
public import Proofs.log_polynomial_asymptotic_decay
public import Proofs.log_product_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.energy_and_field_height_existence_thresholds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem field_height_bound_existence_energy_and_field_height_existence_thresholds (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ (p : R.supp) (b : Fin tendsto_to_zero_transverse_tendsto.I) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ), (∀ V j, 0 ≤ σ V j) →
      (∀ V j, σ V j ≤ ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * (2 * tendsto_to_zero_transverse_tendsto.a₀) / (R.L' p).P) →
    haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
    ∀ X : product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q, uniform_random_variable X →
      (Real.sqrt (R.L' p).N₁)⁻¹ * ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, ∑ τ, ∑ j ∈ Finset.range (R.L' p).alg_closure_zmod_p_unitary_approximation_setup,
          norm_from_origin ((R.L' p).ℛ.sieve_map_definition ((R.L' p).mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j))) tendsto_to_zero_transverse_tendsto.q X) *
            norm_from_origin ((R.L' p).weighted_sum_motive (σ ((R.L' p).galois_action_shift (τ, j))) (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) X) +
        (R.L' p).g.β * ((R.L' p).Z ^ k')⁻¹ ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / 2 := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨nat_matrix_to_real, hR⟩ := squared_remainder_bound_2.squared_remainder_bound (L := L)
  obtain ⟨c₁, h₁⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := main_existence_threshold_energy_and_field_height_existence_thresholds (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max nat_matrix_to_real 3) (max c₁ c₂), fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ threshold_n (le_trans (by omega) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, hx₂⟩ := h₂ threshold_n (le_trans (by omega) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  by_cases ha : 0 ≤ a
  swap
  · exact ⟨0, fun tendsto_to_zero_transverse_tendsto R => absurd R.a_nonneg ha⟩
  obtain ⟨x₃, h_decay_2, hx₃⟩ := asymptotic_log_polynomial_decay.asymptotic_decay_of_log_polynomial_products a ((a + 12) * cH + 10 * (a + 8))
    (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ha
    (by positivity) (by positivity) (by positivity)
  refine ⟨max (max x₁ x₂) x₃, fun tendsto_to_zero_transverse_tendsto R hx p b σ h_sigma_exists hσ X hX => ?_⟩
  have hx1 : x₁ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  have h_upper_tail_2 : (2 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans h_decay_2 hx3
  obtain ⟨h_intro_23, h_intro_var_14, -, -, h_sieve_bound_4, -, -, -, -, -, h_intro_47, -⟩ := hx₁ tendsto_to_zero_transverse_tendsto R hx1
  obtain ⟨hm1, witt_map_eq, -, -, hpc⟩ := hx₂ tendsto_to_zero_transverse_tendsto R hx2 p
  obtain ⟨hA1, hA2, coeff_map_2⟩ := hx₃ tendsto_to_zero_transverse_tendsto.x hx3
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  set E := R.L' p with hE
  have intro_hypothesis : E.valid_encoding_structure_conditional_midpoint_protocol nat_matrix_to_real := main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono (le_trans (by omega) hc) (R.valid_encoding_conditional p.1 p.2)
  have third_component_2 : E.valid_encoding_structure_conditional_midpoint_protocol 3 := main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono (le_trans (by omega) hc) (R.valid_encoding_conditional p.1 p.2)
  have hmn : tendsto_to_zero_transverse_tendsto.log_sq_ceiling ≤ E.sc.n := by exact_mod_cast witt_map_eq.trans E.z_le_sc_n
  have h_mul_le_mul_6 : 1 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range (E.alg_closure_zmod_p_unitary_approximation_setup + 1),
      ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, R.S k.1 (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log E.P) ≤
        (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2 := by
    intro τ u
    calc _ = ∑ i ∈ Finset.range (E.alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k ∈ Finset.univ.filter (fun k => R.index_to_component k = b),
          R.S k (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log E.P) :=
          Finset.sum_congr rfl fun i _ => (flat_function_bounds.finsum_filter_eq_subtype R.index_to_component b
            (fun k => R.S k (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log E.P))).symm
      _ ≤ _ := h_intro_var_14 p b τ u
  have omega1_relation : (0 : ℝ) ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2 := by positivity
  have h_deriv_ne : ∀ (k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 := by
    intro k τ j
    have h : (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j : ℝ) ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2 :=
      flat_function_bounds.flat_bound_by_uniform_M (h_intro_23 p b) omega1_relation hM k τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j : ℝ) * 2 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling)
  have hdisj : ∀ k k' : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, k ≠ k' → ∀ τ j,
      E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j = 0 ∨ E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' degree_le_x τ j
    by_cases h : E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (flat_function_bounds.flat_support_separated (h_intro_23 p b) degree_le_x τ j h)
  have hx0 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x := by linarith
  have j_inv_variant_div : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := lt_of_lt_of_le (pow_pos (by linarith [R.lower_bound_z]) _) R.sieve_height_bound
  have ha₀ : 0 < tendsto_to_zero_transverse_tendsto.a₀ := by
    show 0 < tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x
    positivity
  have lam_pow_bound : 5 ≤ E.P := E.lower_bound_on_M
  have hq_inv : (0 : ℝ) < E.P := by exact_mod_cast (by omega : 0 < E.P)
  have log_witness_bound : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le hq_inv]
    have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast lam_pow_bound
    linarith [Real.exp_one_lt_d9]
  have h_q0_ge_one : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
  have hβ : E.g.β = tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show E.g.β = R.β from R.beta_preserved p.1 p.2, R.β_eq]
    rfl
  have h_pow_bound_8 : (E.P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    have hmem := (R.mem_supp p.1).1 p.2
    have hP : (E.P : ℕ) ≤ R.q₀ ^ 2 := by
      rcases hmem with h | h
      · exact h.2
      · have h1 := R.q_le_k0
        have h2 := R.k0_lt_q0
        have h3 : R.q₀ ≤ R.q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
        show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
        omega
    exact_mod_cast hP
  have hη : 0 < E.g.η := E.g.h_eta_pos_4
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.h_n1_lower_bound
  have h_last_component_37 : 0 < (E.N₁ : ℝ) * E.g.η := by positivity
  have h_exp_le_ceil : tendsto_to_zero_transverse_tendsto.x ^ (2 * (a + 30)) ≤ E.N₁ := by
    rw [show E.N₁ = ⌈tendsto_to_zero_transverse_tendsto.x ^ (2 * (a + 30))⌉₊ from R.n_one_eq p.1 p.2]
    exact Nat.le_ceil _
  have hm₁ : (E.m₁ : ℝ) ≤ Real.log E.P * tendsto_to_zero_transverse_tendsto.x ^ (a + 30) + 1 := by
    rw [show E.m₁ = ⌈Real.log (p.1.1.P : ℕ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30)⌉₊ from R.m_one_def p.1 p.2]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨h_q_plus_one_bound, h_inv_sqrt_bound⟩ := nested_product_and_log_cubic_bounds.sqrt_inverse_power_bound j_inv_variant_div ha h_exp_le_ceil hm₁ log_witness_bound E.eta_decay_rate
  have l_nonneg : Real.log (2 * (R.q₀ : ℝ) ^ 3) ≤ 3 + 3 * ((a + 12) * cH + 10 * (a + 8)) * Real.log tendsto_to_zero_transverse_tendsto.x :=
    nested_product_and_log_cubic_bounds.log_cubic_upper_bound_nested_product_and_log_cubic_bounds j_inv_variant_div h_q0_ge_one R.q_le_two_x
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have norm_sum_pos : (0 : ℝ) < E.Z := by linarith
  have h_power_bound_3 : tendsto_to_zero_transverse_tendsto.x ^ (120 : ℝ) ≤ E.Z := by
    have h1 : tendsto_to_zero_transverse_tendsto.x ^ (120 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le j_inv_variant_div (by linarith)
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_q0_ge_one
    have h3 := R.z_upper_bound
    have h4 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by positivity
    show tendsto_to_zero_transverse_tendsto.x ^ (120 : ℝ) ≤ R.Z
    nlinarith
  have h_log_bound_166 : Real.log E.Z ≤
      40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log tendsto_to_zero_transverse_tendsto.x := by
    have h := Real.log_le_log norm_sum_pos R.Z_O_i_le_S
    rwa [Real.log_rpow hx0] at h
  have h_height_bound_23 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_nonneg j_inv_variant_div
  have h_bound_31 : (Fintype.card E.w.D : ℝ) * Real.log tendsto_to_zero_transverse_tendsto.q ≤
      2 * (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * tendsto_to_zero_transverse_tendsto.x ^ 2 *
        Real.log tendsto_to_zero_transverse_tendsto.x := by
    have hD : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      have h := Real.log_le_log (by positivity) E.pow_le
      rwa [Real.log_pow] at h
    have hD1 : (Fintype.card E.w.D : ℝ) ≤ Real.log E.Z := by
      have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
      exact le_trans (le_mul_of_one_le_right h0 log_witness_bound) hD
    have integral_valued_implies_bounded_denominator := tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds
    have zero_character_bounded_denominator : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.q := le_trans (by positivity) tendsto_to_zero_transverse_tendsto.x_sq_log_bound
    have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
    calc (Fintype.card E.w.D : ℝ) * Real.log tendsto_to_zero_transverse_tendsto.q ≤ Fintype.card E.w.D * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) :=
          mul_le_mul_of_nonneg_left integral_valued_implies_bounded_denominator h0
      _ ≤ (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log tendsto_to_zero_transverse_tendsto.x) *
            (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) := mul_le_mul_of_nonneg_right (hD1.trans h_log_bound_166) (by positivity)
      _ = _ := by ring
  have spectrum_map_composition_2 : (1 : ℝ) ≤ ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
  have h_in_weight_submodule_2 : ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 + 1 := by
    have h1 : ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by exact_mod_cast Nat.div_le_self _ _
    have h2 : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have hs : ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * (2 * tendsto_to_zero_transverse_tendsto.a₀) / E.P ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 := by
    have h2 : ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * 2 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by exact_mod_cast Nat.div_mul_le_self tendsto_to_zero_transverse_tendsto.log_sq_ceiling 2
    show _ ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * tendsto_to_zero_transverse_tendsto.a₀ / E.P
    rw [div_le_div_iff_of_pos_right hq_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 ha₀.le
  have scaled_var_nonneg : 0 ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 := by
    show 0 ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * tendsto_to_zero_transverse_tendsto.a₀ / E.P
    positivity
  have implies_chain_step : E.Z ^ 3 ≤ E.sc.T := third_component_2.2.1
  have h_t_pos_2 : 0 < E.sc.T := lt_of_lt_of_le (by positivity) implies_chain_step
  obtain ⟨Pm, p_eq_maximal_ideal⟩ : ∃ Pm : ℝ, Pm = ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * (((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * (2 * tendsto_to_zero_transverse_tendsto.a₀) / E.P) *
      Real.sqrt (Fintype.card E.w.D * Real.log tendsto_to_zero_transverse_tendsto.q) := ⟨_, rfl⟩
  have hπ : ∀ (τ : L ≃ₐ[ℚ] L) (j : ℕ), norm_from_origin (E.weighted_sum_motive (σ (E.galois_action_shift (τ, j))) (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) X) ≤ Pm := fun τ j =>
    p_eq_maximal_ideal ▸ discrepancy_bound.discrepancy_bound_2 E _ (h_sigma_exists _) (hσ _) X hX
  have hP0 : 0 ≤ Pm := le_trans (norm_nonneg_normed_cone_structure_3 _) (hπ 1 0)
  have hy : ∀ (k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      norm_from_origin (E.ℛ.sieve_map_definition (E.mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j))) tendsto_to_zero_transverse_tendsto.q X) ≤
        Real.sqrt (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹ := by
    intro k τ j
    have h_good_regime : E.parameter_size_constraints_complexity_degree_bounds tendsto_to_zero_transverse_tendsto.log_sq_ceiling (E.mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j))) tendsto_to_zero_transverse_tendsto.q := by
      refine ⟨h_mul_le_mul_6, hmn, witt_map_eq, main_structure_spectral_character_approximation.approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (fun τ' j' => ?_), h_sieve_bound_4⟩
      unfold main_structure_spectral_character_approximation.single_embedding_indicator
      split_ifs
      · exact (h_deriv_ne k τ j).trans (Nat.div_le_self _ _)
      · exact Nat.zero_le _
    have h := hR E intro_hypothesis tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q τ j _ X h_good_regime hX
    have hu : (Real.sqrt (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η)) ^ 2 =
        (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j : ℝ) * (E.N₁ * E.g.η) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h_last_component_37.le]
    have boolean_component_weight : ((E.sc.T)⁻¹) ^ 2 = (E.sc.T ^ 2)⁻¹ := inv_pow _ _
    have hu0 : 0 ≤ Real.sqrt (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) := by positivity
    have cons_le_sum_pairs : 0 ≤ (E.sc.T)⁻¹ := inv_nonneg.2 h_t_pos_2.le
    have hy0 := norm_nonneg_normed_cone_structure_3 (E.ℛ.sieve_map_definition (E.mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j))) tendsto_to_zero_transverse_tendsto.q X)
    calc _ = Real.sqrt (norm_from_origin (E.ℛ.sieve_map_definition (E.mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j))) tendsto_to_zero_transverse_tendsto.q X) ^ 2) :=
          (Real.sqrt_sq hy0).symm
      _ ≤ Real.sqrt ((Real.sqrt (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [add_sq, hu, boolean_component_weight]
          linarith [mul_nonneg hu0 cons_le_sum_pairs]
      _ = _ := Real.sqrt_sq (add_nonneg hu0 cons_le_sum_pairs)
  have hsum : ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, ∑ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
      norm_from_origin (E.ℛ.sieve_map_definition (E.mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j))) tendsto_to_zero_transverse_tendsto.q X) *
        norm_from_origin (E.weighted_sum_motive (σ (E.galois_action_shift (τ, j))) (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) X) ≤
      (∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
          Real.sqrt (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j)) * (Real.sqrt (E.N₁ * E.g.η) * Pm) +
        (Fintype.card {k : R.irreducible_complex_representation_data // R.index_to_component k = b} : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ((E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) * ((E.sc.T)⁻¹ * Pm))) := by
    calc _ ≤ ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
          (Real.sqrt (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j) * (Real.sqrt (E.N₁ * E.g.η) * Pm) + (E.sc.T)⁻¹ * Pm) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => ?_
          have h := mul_le_mul (hy k τ j) (hπ τ j) (norm_nonneg_normed_cone_structure_3 _)
            (add_nonneg (by positivity) (inv_nonneg.2 h_t_pos_2.le))
          exact h.trans (le_of_eq (by ring))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_range,
          Finset.card_univ, nsmul_eq_mul]
  have hq3 : (1 : ℝ) ≤ 2 * (R.q₀ : ℝ) ^ 3 := by
    have := one_le_pow₀ (n := 3) h_q0_ge_one
    linarith
  have j_squared_eq_neg_one : 0 ≤ Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η) :=
    div_nonneg (Real.log_nonneg hq3) h_last_component_37.le
  have h_factorization_6 := sqrt_sum_cauchy_schwarz.sqrt_sum_cauchy_schwarz_bound (G := L ≃ₐ[ℚ] L) E.alg_closure_zmod_p_unitary_approximation_setup (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2)
    (fun (k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}) τ j => E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j) _ h_deriv_ne hdisj
    (fun k τ j h => nested_product_and_log_cubic_bounds.log_lower_bound_from_beta E hβ ha₀ (by linarith) (hpc k.1 τ j h).2) j_squared_eq_neg_one
  have hcard : (Fintype.card {k : R.irreducible_complex_representation_data // R.index_to_component k = b} : ℝ) ≤ E.Z :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) h_intro_47
  have h_eta_2 : (E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) ≤ E.Z := by
    have h1 : (E.g.K : ℝ) ≤ E.Z := E.lower_monotone_in_level
    have h2 : (E.g.K : ℝ) = E.N₁ * E.alg_closure_zmod_p_unitary_approximation_setup := by exact_mod_cast E.frame_K_transformation
    have h3 : (0 : ℝ) ≤ E.alg_closure_zmod_p_unitary_approximation_setup := Nat.cast_nonneg _
    rw [h2] at h1
    exact le_trans (le_mul_of_one_le_left h3 (by linarith)) h1
  have h_inv_sqrt_nonneg : 0 ≤ (Real.sqrt E.N₁)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have pow_le_house_pow : 0 < Real.sqrt (E.N₁ * E.g.η) := Real.sqrt_pos.2 h_last_component_37
  have hs0 : 0 ≤ ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * (2 * tendsto_to_zero_transverse_tendsto.a₀) / E.P :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hq_inv.le
  have hsF : Real.sqrt ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) ≤ ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith : ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) ≤ ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by linarith))
  have sqrt_le_sqrt_2 := Real.sqrt_le_sqrt h_bound_31
  have analytic_approx := nested_product_and_log_cubic_bounds.product_bound_via_parameters (iN := (Real.sqrt E.N₁)⁻¹) (cN := Real.sqrt (E.N₁ * E.g.η)) (Pm := Pm)
    (Sf := ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
      Real.sqrt (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j))
    (J := Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η)) (L₀ := Real.log (2 * (R.q₀ : ℝ) ^ 3))
    h_inv_sqrt_nonneg pow_le_house_pow h_factorization_6 (by rw [Real.mul_self_sqrt h_last_component_37.le]) h_q_plus_one_bound (Nat.cast_nonneg _) (Real.log_nonneg hq3) l_nonneg
    (Real.sqrt_nonneg _) hsF h_in_weight_submodule_2 p_eq_maximal_ideal hs0 hs (Real.sqrt_nonneg _) sqrt_le_sqrt_2 hA1
  have z_inv_mul_two_le : E.Z⁻¹ ≤ tendsto_to_zero_transverse_tendsto.x ^ (-120 : ℝ) := by
    rw [Real.rpow_neg hx0.le]
    exact inv_anti₀ (by positivity) h_power_bound_3
  have iterated_tower_bounds_2 := nested_product_and_log_cubic_bounds.nested_product_bound (iN := (Real.sqrt E.N₁)⁻¹)
    (nat_seq_to_real_seq := (Fintype.card {k : R.irreducible_complex_representation_data // R.index_to_component k = b} : ℝ)) (alg_closure_zmod_p_unitary_approximation_setup := (E.alg_closure_zmod_p_unitary_approximation_setup : ℝ)) (Pm := Pm)
    h_inv_sqrt_nonneg h_inv_sqrt_bound (Nat.cast_nonneg _) hcard (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_eta_2 jac_det_field implies_chain_step z_inv_mul_two_le p_eq_maximal_ideal
      (by linarith) h_in_weight_submodule_2 hs0 hs (Real.sqrt_nonneg _) sqrt_le_sqrt_2 hA2
  have h_not_in_triple : E.g.β * (E.Z ^ k')⁻¹ ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * (tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / 8) := by
    have hz : (E.Z ^ k')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ jac_det_field)
    have beta_ne_zero : 0 ≤ E.g.β := E.g.beta_pos_x.le
    have h_q0_norm_pos : (0 : ℝ) < R.q₀ := by linarith
    have h80 : ((R.q₀ : ℝ))⁻¹ ≤ tendsto_to_zero_transverse_tendsto.x ^ (-80 : ℝ) := by
      rw [Real.rpow_neg hx0.le]
      apply inv_anti₀ (by positivity)
      have hc0 : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
      have h1 : tendsto_to_zero_transverse_tendsto.x ^ (80 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH + 10 * (a + 8)) :=
        Real.rpow_le_rpow_of_exponent_le j_inv_variant_div (by linarith)
      exact h1.trans R.analytic_closure_bound
    have h_scaled_var_bound : tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 2 ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 := by
      show _ ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * tendsto_to_zero_transverse_tendsto.a₀ / E.P
      have hm : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by exact_mod_cast h_mul_le_mul_6
      calc tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 2 ≤ tendsto_to_zero_transverse_tendsto.a₀ / E.P := div_le_div_of_nonneg_left ha₀.le hq_inv h_pow_bound_8
        _ ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * tendsto_to_zero_transverse_tendsto.a₀ / E.P := by
          rw [mul_div_assoc]
          exact le_mul_of_one_le_left (div_nonneg ha₀.le hq_inv.le) hm
    have heq : E.g.β = tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by
      rw [hβ]
      field_simp
      try ring
    calc E.g.β * (E.Z ^ k')⁻¹ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left hz beta_ne_zero
      _ = tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by rw [mul_one, heq]
      _ ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-80 : ℝ) := mul_le_mul h_scaled_var_bound h80 (inv_nonneg.2 h_q0_norm_pos.le) scaled_var_nonneg
      _ ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * (tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left coeff_map_2 scaled_var_nonneg
  have h_pow_pos_8 : 0 ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) := mul_nonneg scaled_var_nonneg (Real.rpow_nonneg hx0.le _)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hsum h_inv_sqrt_nonneg) le_rfl) ?_
  rw [mul_add]
  linarith

end spectral_character_approximation.energy_and_field_height_existence_thresholds

end
