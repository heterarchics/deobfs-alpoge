module

public import Proofs.sieve_weighted_bounds
public import Proofs.rational_box_approximation

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace rational_approximation_existence_2

theorem rational_approximation_sum_rational_approximation_existence_3 (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {y z w_point z_value : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : is_nonpositive_on_special_set (w_point ⊞₂ z_value))
    (hd₁ : dist y w_point ≤ ε₁) (hd₂ : dist z z_value ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.supported_by_K_only * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.supported_by_K_only * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      norm_from_origin (proj_onto_set u) ≤ δ ∧ dist u (w_point ⊞₂ z_value) ≤ 4 * (w.supported_by_K_only + 1) * (ε₁ + ε₂ + 5 * δ) := by
  exact rational_approximation_of_box_plus w hy hz hR₁ hR₂ hN hd₁ hd₂ hδ hδ1

end rational_approximation_existence_2

end spectral_character_approximation
