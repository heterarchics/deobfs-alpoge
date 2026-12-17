module

public import Proofs.zmod_tuple_bijections
public import Proofs.sieve_approximation_bound_6
public import Proofs.filter_main_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem filter_main_lower_bound : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (pairwise_ord_bounded : ℝ),
      (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) →
      (κ : ℝ) * (m + 1) * (1 + Real.log pairwise_ord_bounded) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * pairwise_ord_bounded * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.field_sieve_data sc (Q i) (Cone.truncate_at_j n' (𝒥.indicator 1))) (v : option_int_type),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b) (filter_construction_from_bijective (κ := κ) J v) (make_filter_object m v (lifted_eval 𝓔 N)) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  exact main_approximation_inequality.main_approximation_bound_main_approximation_inequality

theorem filter_main_upper_bound : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N ϖ R) (approximation_data_field_sieve_construction.scaled_cycle (5 * m : ℝ≥0))
        (zmod_equidistribution_main.sieve_decay_power sc 6) := by
  exact filter_main_bound.filter_main_bound_existence

end spectral_character_approximation.Filter
