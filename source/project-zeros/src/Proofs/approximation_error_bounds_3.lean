module

public import Proofs.energy_increment_bound
public import Proofs.measurable_map_decomposition
public import Proofs.bessel_bound_iteration
public import Proofs.convolution_associativity
public import Proofs.component_independence
public import Proofs.height_scaling_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem corrected_maps_and_height_bounds.approx_condition_monotone_in_delta {E : main_structure_spectral_character_approximation L} {m r : ℕ} {δ δ' : ℝ} {a : bounded_measurable_function L} (h : E.closeness_condition m r δ a)
    (hδ : δ ≤ δ') : E.closeness_condition m r δ' a := by
  intro q q' _ _ X X' hq hq' hX hX' hpr
  exact le_trans (h q q' X X' hq hq' hX hX' hpr) hδ

theorem bounded_error_inequality (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.B (E.S.base_point F.u) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.base_point F.sigma_weighted_sum) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := corrected_maps_and_height_bounds.energy_increment_lower_bound hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := corrected_maps_and_height_bounds.step_shift_composition hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := corrected_maps_and_height_bounds.bessel_bound_iteration_step hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := corrected_maps_and_height_bounds.pair_evaluation_lower_bound_one_step hH (k + 1)
  obtain ⟨h5_witness, h_witness_20, h₅⟩ := corrected_maps_and_height_bounds.b_difference_lower_bound hH (k + 1)
  obtain ⟨h_coord_height, c₆, h₆⟩ := corrected_maps_and_height_bounds.height_bound_with_scaling_corrected_maps_and_height_bounds hH (k + 1)
  refine ⟨k₁ + k₂ + k₃ + k₄ + h5_witness + h_coord_height, c₁ + c₂ + c₃ + c₄ + h_witness_20 + c₆, ?_⟩
  intro E hE F hR
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_has_fderiv_2 : ∀ k₀ : ℕ, k₀ ≤ k₁ + k₂ + k₃ + k₄ + h5_witness + h_coord_height → E.closeness_condition F.m F.r (E.Z ^ k₀)⁻¹ (E.weighted_step_function F.v) := by
    intro k₀ hk₀
    refine corrected_maps_and_height_bounds.approx_condition_monotone_in_delta hR ?_
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ (by linarith) hk₀)
  have s₁ := h₁ E (hE.mono (by omega)) F (h_has_fderiv_2 k₁ (by omega))
  have s₂ := h₂ E (hE.mono (by omega)) F (h_has_fderiv_2 k₂ (by omega))
  have s₃ := h₃ E (hE.mono (by omega)) F (h_has_fderiv_2 k₃ (by omega))
  have s₄ := h₄ E (hE.mono (by omega)) F (h_has_fderiv_2 k₄ (by omega))
  have s₅ := h₅ E (hE.mono (by omega)) F (h_has_fderiv_2 h5_witness (by omega))
  have s₆ := h₆ E (hE.mono (by omega)) F (h_has_fderiv_2 h_coord_height (by omega))
  have hb : 0 < E.g.β := E.g.beta_pos_x
  have hi : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos (by linarith) k)
  have h_char_eval : E.Z⁻¹ * 6 ≤ 1 := by
    calc E.Z⁻¹ * 6 = 6 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h_sum_bound_3 : E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 = (E.g.β * (E.Z ^ k)⁻¹) * (E.Z⁻¹ * 6) := by
          rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left h_char_eval (mul_pos hb hi).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
