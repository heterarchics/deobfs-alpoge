module

public import Proofs.weighted_sum_construction
public import Proofs.bilinear_form_divisibility

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem upper_set (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.B (E.S.base_point (base_plus_constant_weighted F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.base_point F.sigma_plus_vertex) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.lower_bound_z
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.beta_pos_x.le (inv_nonneg.2 (pow_pos one_point_weighted_sum_probabilistic_independence_bounds k).le)
  rw [bilinear_form_swap_identity E F]
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums

end
