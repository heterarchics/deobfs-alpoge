module

public import Proofs.sieve_lift_constructions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

def main_existence_statement_sieve_constructions : Prop :=
  ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → zmod_equidistribution_main.sieve_condition sc →
    ∀ (ε Θ : ℝ) (r κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → r ≤ sc.n → (r : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
      ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ), kl ≤ i₀ → i₀ + uniform_zero_bound ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
    ∃ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (lifted_eval 𝓔 N) ∧
      (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        matrix_word_data.corner_distance_structure (filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R) (matrix_word_data.perturbed_element_construction (5 * m : ℝ≥0) id (filter_refinement 𝓔 N ϖ R))
            (zmod_equidistribution_main.sieve_decay_power sc 6) ∧
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
          (∀ (α : is_norm_on_R2 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
            Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.field_sieve_data sc Q (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α))) →
          ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
            Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N ϖ R)
              (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) (C * r ^ 2 * √(ε * κ))

end spectral_character_approximation.Filter
