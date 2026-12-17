module
public import Proofs.shear_matrix_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.monotone_approximability_radius

open additive_combinatorics_sieve entropy_decomposition_determinant normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem bounded_coeff_monotone_increasing {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {R R' o : ℝ} (h : approximable_by_ball y R o)
    (hR : R ≤ R') : approximable_by_ball y R' o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd⟩

end spectral_character_approximation.main_sieve_estimate.monotone_approximability_radius
