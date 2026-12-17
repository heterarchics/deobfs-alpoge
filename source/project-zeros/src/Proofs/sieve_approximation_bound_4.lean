module
public import Proofs.weighted_sum_construction_3
public import Proofs.additive_combinatorics_sieve_11
import Proofs.cone_solution_preservation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem main_existence_bound_sieve_approximation : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ i₁ kl uniform_zero_bound : ℕ, sc.ω.weight_exception_sum_bound (zmod_equidistribution_main.sieve_decay_power sc 6) fun P =>
        approx_pair_shift_probabilistic_independence_bounds_2 (zmod_equidistribution_main.sieve_decay_power sc 6) (build_W_prime_M_F_from_E sc.n ϖ 0 r g f P) (build_cone_element_from (w := w) r 0 r sc.n g i₁ kl uniform_zero_bound P) := by
  exact cone_construction_equidistribution.main_existence_bound_sieve_approximation

end spectral_character_approximation.normalization_structure
