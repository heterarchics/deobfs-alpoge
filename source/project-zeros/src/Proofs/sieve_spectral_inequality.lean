module
public import Proofs.spectral_frame_parameters
public import Proofs.gauss_sum_spectral_approx
public import Proofs.frame_lower_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem sieve_main_inequality_spectral_character_approximation (hH : uniform_nonempty_property) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (ch : Finset σ) (q' ceiling_of_N : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (ceiling_of_N α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, ceiling_of_N α = product_primes_containing Q A α) →
      (∀ α ∈ ch, (ceiling_of_N α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (E : ∀ k : σ × Fin N, product_finite_type → ZMod (ceiling_of_N k.1))
      (X' : ∀ k : σ × Fin N, product_finite_type → ZMod (q' k.1)), uniform_random_variable (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.apply_pl_b_to_v (Q j) (w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X'))
          (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω (Q j) (A j) (combine_zmod_values ch X₁ E X')) -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 ≤
      w.apply_pl_b_to_v (Q j) (w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X'))
        ((scaling_factor_spectral_character_approximation sc g).toNNReal • w.build_mf_from_x1_e ch X₁ E) := by
  obtain ⟨c1, h1⟩ := main_frame_inequality hH
  obtain ⟨c2, h2⟩ := frame_lower_bound_inequality hH
  refine ⟨max c1 c2, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' ceiling_of_N _ _ m Q A hQ pair_second_component hA h_n_inl h_log_le_transfer X₁ E X' hU j
  have e1 := h1 c' (le_trans (le_max_left _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' ceiling_of_N m Q A hQ pair_second_component hA
    h_n_inl h_log_le_transfer X₁ E X' hU j
  have e2 := h2 c' (le_trans (le_max_right _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' ceiling_of_N m Q A hQ pair_second_component hA
    h_n_inl h_log_le_transfer X₁ E X' hU j
  have hsplit : ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by ring
  rw [hsplit]
  linarith

end spectral_character_approximation
