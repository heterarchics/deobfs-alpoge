module

public import Proofs.lattice_sieve_indicator

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_structure_and_tower_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem row_construction_properties {g : Parameters} {i₀ kl uniform_zero_bound m k d n : ℕ} (hK : i₀ + uniform_zero_bound ≤ g.K) (hmn : m ≤ n)
    (factorial_divisibility_preservation : k + (d + 1) = m) {row : ℕ} (height_bound_bilinear : row ≤ k) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (replace_one_with_threshold m k (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) row) ∧ additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (binarize_function (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) row) ∧
      g.consistent_weighting (replace_one_with_threshold m k (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) row) ∧ g.consistent_weighting (binarize_function (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) row) := by
  classical
  obtain ⟨⟨htm, -, h_sieve_bound_6, h_height_pair_u_one⟩, ⟨htc, hto⟩, h_div_le_self_3⟩ := properties_lattice_sieve_indicator_bounds (kl := kl) hK hmn d row
  obtain ⟨-, -, -, hbl, -⟩ := recurrence_decomposition (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) factorial_divisibility_preservation height_bound_bilinear
  have quad_eq_three_q := (indicator_properties_lattice_sieve_indicator_bounds (kl := kl) (k := m) (row := row) hK hmn).2.2
  have padic_val_bound : ∀ j μ, iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ ≤ 1 := fun j μ =>
    (h_div_le_self_3 j μ).trans (by rcases quad_eq_three_q j μ with h | h <;> simp [h])
  have bound_monotone_exponent : ∀ j μ, iterative_threshold_construction g i₀ kl uniform_zero_bound m d row (j + 1) μ = 1 → iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = 1 := by
    intro j μ h
    have h' := h_sieve_bound_6 j μ
    rw [h] at h'
    exact le_antisymm (padic_val_bound j μ) h'
  refine ⟨⟨fun j => ?_, ⟨threshold_ratio m k, hbl⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩⟩
  · exact Measurable.ite (p := fun μ => iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const (htm j)
  · by_cases h1 : iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = 1
    · calc replace_one_with_threshold m k (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) row (j + 1) μ ≤ threshold_ratio m k := hbl _ _
        _ = replace_one_with_threshold m k (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) row j μ := by simp [replace_one_with_threshold, h1]
    · have h2 : iterative_threshold_construction g i₀ kl uniform_zero_bound m d row (j + 1) μ ≠ 1 := fun h => h1 (bound_monotone_exponent j μ h)
      simpa [replace_one_with_threshold, h1, h2] using h_sieve_bound_6 j μ
  · funext μ
    simp [replace_one_with_threshold, h_height_pair_u_one j hj]
  · exact Measurable.ite (p := fun μ => iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const measurable_const
  · simp only [binarize_function]
    split_ifs <;> simp
  · by_cases h2 : iterative_threshold_construction g i₀ kl uniform_zero_bound m d row (j + 1) μ = 1
    · simp [binarize_function, h2, bound_monotone_exponent j μ h2]
    · simp [binarize_function, h2]
  · funext μ
    simp [binarize_function, h_height_pair_u_one j hj]
  · simp only [replace_one_with_threshold]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [replace_one_with_threshold, hto j μ hμ]
  · simp only [binarize_function]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [binarize_function, hto j μ hμ]

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_structure_and_tower_bounds
