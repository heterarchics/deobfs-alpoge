module
public import Proofs.lattice_encoding_bounds
public import Proofs.sieve_relation_monotone
public import Proofs.nonempty_existence_rewrite
public import Proofs.refined_bound_existence
public import Proofs.product_split_reindex
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_construction_estimates

open Classical

theorem existence_of_threshold_for_nonempty_lattice_solution (hH : additive_combinatorics_sieve.uniform_nonempty_property) (hT : pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ x_threshold : ℝ, 0 < x_threshold ∧ ∀ residue_norm_map : ℝ,
    ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C₁ K c : ℕ, ∀ B : ℝ, ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ U : ℝ) (n κ kl uniform_zero_bound triangular_number_shifted R W N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → lattice_parameter_constraints ce C₁ c B x sc h η ε Θ n κ kl uniform_zero_bound triangular_number_shifted R → ε = (n : ℝ) ^ (-x_threshold) →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n → η ≤ x ^ (-h₀) → x ≤ Θ →
      (R : ℝ) ≤ base_height_threshold h * Θ ^ (C₁ + 1) → Real.log triangular_number_shifted ≤ residue_norm_map * n * Real.log n →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ triangular_number_shifted →
      (triangular_number_shifted : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
    Nonempty (weight_structure_sieve_construction_estimates w sc h η β n (Fin κ × Fin N) q q₁
        (indexed_masked_matrix η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (index_triple_type_lattice_encoding_matrix_bounds κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (index_triple_type_lattice_encoding_matrix_bounds κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (index_triple_type_lattice_encoding_matrix_bounds κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨h_threshold, hO⟩ := nonempty_existence_refined.main_nonempty_existence hH hT
  refine ⟨h_threshold, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨C, hC, hO⟩ := hO ce hce
  refine ⟨2 * C₀ + 8, by positivity, fun residue_norm_map => ?_⟩
  obtain ⟨C', hC', hM⟩ := nonempty_existence_refined.existence_of_refined_bound C₀ C residue_norm_map hC₀ hC
  refine ⟨C', hC', fun ϑ A h_threshold_pos => ?_⟩
  obtain ⟨C₁, K, c₁, hO⟩ := hO (max A 0)
  obtain ⟨c₀, hM⟩ := hM ϑ A h_threshold_pos K
  refine ⟨1, one_pos, C₁, K, max c₁ c₀, fun B => ?_⟩
  obtain ⟨x₁, hM⟩ := hM ce B
  refine ⟨max x₁ 10000, fun x w sc h η ε Θ U n κ kl uniform_zero_bound triangular_number_shifted R W N q q₁ _ _ hx hS hε hn₁ hn₂ hn₃ hn₄ hη h_x_le_theta hR
    term_cyqaoq hq₁ hq q_monic_lift h_size_component_2 hY hU₁ hU₂ hN₁ hK₁ hK₂ => ?_⟩
  have hx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have h_x_le_shift : (10000 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hε0 : 0 < ε := hS.ε_pos
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) hS.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have one_le_ht : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have hS₁ : lattice_parameter_constraints ce C₁ c₁ B x sc h η ε Θ n κ kl uniform_zero_bound triangular_number_shifted R := hS.mono hx0 le_rfl (le_max_left _ _)
  have h_regulator_bound : lattice_parameter_constraints ce C₁ c₀ B x sc h η ε Θ n κ kl uniform_zero_bound triangular_number_shifted R := hS.mono hx0 le_rfl (le_max_right _ _)
  have eta_bound : η ≤ 1 / 10000 := by
    rw [Real.rpow_neg_one] at hη
    calc η ≤ x⁻¹ := hη
      _ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_x_le_shift
  have h_in_weight_le : ((C₁ : ℝ) / ε) ^ n * sc.T ^ c₁ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (le_max_left _ _)) (by positivity)) hq₁
  have h_growth_bound_4 : (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c₁ ≤ triangular_number_shifted :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (le_max_left _ _)) (by positivity)) h_size_component_2
  have hY' : (triangular_number_shifted : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₁ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_ht (le_max_left _ _)) (by positivity)) hY
  obtain ⟨I⟩ := hO B x w sc h η ε Θ U β n κ kl uniform_zero_bound triangular_number_shifted R W q q₁ hS₁ hx0 hβ hβ' eta_bound hR h_in_weight_le hq q_monic_lift h_growth_bound_4 hY' hU₁ hU₂
  exact hM x w sc h η ε Θ U β n κ triangular_number_shifted N q q₁ hx₁ h_regulator_bound.transcendental_adjoin_dedekind_finite hε hS.kappa_threshold hn₁ hn₂ hn₃ hn₄ h_x_le_theta h_regulator_bound.theta_c_le_t term_cyqaoq hU₁ hU₂
    hN₁ hK₁ hK₂ I

end spectral_character_approximation.Base
