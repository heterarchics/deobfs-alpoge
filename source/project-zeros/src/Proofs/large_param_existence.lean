module
public import Proofs.weight_profile_sieve
public import Proofs.lattice_encoding_bounds
public import Proofs.lattice_solution_threshold
public import Proofs.base_choice_existence
public import Proofs.sieve_certificate
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_construction_estimates

open Classical

theorem main_existence_large_parameter_theorem (hH : additive_combinatorics_sieve.uniform_nonempty_property) (hT : pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ x_threshold : ℝ, 0 < x_threshold ∧ ∀ carlson_lucks_ideal : ℝ,
    ∃ C C' : ℝ, carlson_lucks_ideal ≤ C ∧ 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (carlson_lucks_ideal + 2 * x_threshold) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h U : ℝ), sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (weight_structure_sieve_construction_estimates w sc h η β n (Fin ⌈((n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊ × Fin N) (2 ^ eq) (2 ^ eq₁)
        (indexed_masked_matrix η n) ⌊Real.log ((n : ℝ) ^ (-x_threshold)) / η⌋
        (C' * h * Fintype.card (index_triple_type_lattice_encoding_matrix_bounds ⌈((n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (index_triple_type_lattice_encoding_matrix_bounds ⌈((n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (index_triple_type_lattice_encoding_matrix_bounds ⌈((n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨h_threshold, hW⟩ := existence_of_threshold_for_nonempty_lattice_solution hH hT
  refine ⟨max h_threshold 20, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨x_threshold, c_plus_eps_pos, hW⟩ := hW ce (le_trans (le_max_left _ _) hce) C₀ β hC₀ hβ hβ'
  refine ⟨x_threshold, c_plus_eps_pos, fun carlson_lucks_ideal => ?_⟩
  obtain ⟨C, residue_norm_map, quotient_group_bound, h_module_ext⟩ := choice x_threshold c_plus_eps_pos carlson_lucks_ideal
  obtain ⟨C', hC', hW⟩ := hW residue_norm_map
  refine ⟨C, C', quotient_group_bound, hC', fun ϑ A h_threshold_pos => ?_⟩
  obtain ⟨h₀, hh₀, C₁, K, c₀, hW⟩ := hW ϑ A h_threshold_pos
  refine ⟨h₀, hh₀, fun a => ?_⟩
  obtain ⟨a', c, -, h_module_ext⟩ := h_module_ext ϑ h₀ a h_threshold_pos hh₀ C₁ K c₀
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, h_module_ext⟩ := h_module_ext ce (le_trans (le_max_right _ _) hce) B
  obtain ⟨x₁, hW⟩ := hW B
  refine ⟨max x₀ x₁, fun x hx η hη₁ hη₂ n hn₁ hn₂ => ?_⟩
  obtain ⟨N, eq, eq₁, hN₁, norm_eq_a, heq, h_ineq_3, h_log_nonneg_29, h_module_ext⟩ :=
    h_module_ext x (le_trans (le_max_left _ _) hx) η hη₁ hη₂ n hn₁ hn₂
  refine ⟨N, eq, eq₁, hN₁, norm_eq_a, heq, h_ineq_3, h_log_nonneg_29, fun w sc h U hS hn₃ hn₄ hU₁ hU₂ => ?_⟩
  obtain ⟨Θ, kl, uniform_zero_bound, triangular_number_shifted, R, W, hSt, h_x_le_theta, hR, term_cyqaoq, hq₁, hq, q_monic_lift, h_size_component_2, hY, hK₁, hK₂⟩ :=
    h_module_ext sc h hS hn₃ hn₄
  exact hW x w sc h η _ Θ U n _ kl uniform_zero_bound triangular_number_shifted R W N (2 ^ eq) (2 ^ eq₁) (le_trans (le_max_right _ _) hx) hSt rfl
    hn₁ hn₂ hn₃ hn₄ hη₂ h_x_le_theta hR term_cyqaoq hq₁ hq q_monic_lift h_size_component_2 hY hU₁ hU₂ hN₁ hK₁ hK₂

end spectral_character_approximation.Base
