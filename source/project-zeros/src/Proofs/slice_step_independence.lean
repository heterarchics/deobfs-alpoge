module

public import Proofs.slice_truncation_counting
public import Proofs.scale_invariance_sieve_cone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem slice_independent_of_step_size {N k M : ℕ} (f : Fin N → ℤ → ℕ) {h η : ℝ} (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α m : ℕ) :
    count_active_slices (slice D Θ (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η m =
      count_active_slices (slice D Θ (combined_weight_element_with_hbar (n := k) f 1 η r 1 β i) α) 1 η m := by
  have e : slice D Θ (combined_weight_element_with_hbar (n := k) f h η r h β i) α =
      fun j μ => slice D Θ (combined_weight_element_with_hbar (n := k) f 1 η r 1 β i) α j (μ / h) := by
    funext j μ
    simp only [slice, scale_invariance_sieve_cone_convolution_main_constructions_3 f hh η r β i j μ]
  rw [e, scale_invariance_sieve_cone_convolution_main_constructions_4 _ hh]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
