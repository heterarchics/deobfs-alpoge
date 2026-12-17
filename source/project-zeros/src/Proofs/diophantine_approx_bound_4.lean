module

public import Proofs.power_ratio_indicator_bilinear
public import Proofs.bilinear_form_bounds
public import Proofs.lipschitz_approximation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_bound_diophantine_approximation_main_10_2 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
      dist F.stab_preserved_under F.x' ≤ E.g.β * (E.Z ^ k)⁻¹ ∧ E.S.lub_value F.stab_preserved_under = 0 :=
  lipschitz_approximation.approximation_existence_lipschitz_approximation hH

end spectral_character_approximation.main_structure_spectral_character_approximation

end
