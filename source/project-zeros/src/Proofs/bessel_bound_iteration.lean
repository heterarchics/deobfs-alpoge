module

public import Proofs.coordinate_independence_pairing
public import Proofs.beta_hyperbolic_lower_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bessel_bound_iteration_step (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.B (E.S.base_point (corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.base_point ((corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F) ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_U_maps F)) := by
  intro k
  obtain ⟨ceiling_quotient_formula, c1, h1⟩ := hyperbolic_beta_inequality.beta_lower_bound_hyperbolic_beta_inequality hH (k + 1)
  obtain ⟨degree_formula_local_embedding_approximation, c2, h2⟩ := hyperbolic_beta_inequality.main_inequality_bound_hyperbolic_beta_inequality hH (k + 1)
  refine ⟨max ceiling_quotient_formula degree_formula_local_embedding_approximation, max c1 c2, ?_⟩
  intro E hE F hF
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_closeness_mono : ∀ {m r : ℕ} {a : bounded_measurable_function L} {δ δ' : ℝ}, δ ≤ δ' → E.closeness_condition m r δ a → E.closeness_condition m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication
    exact (h q q' X X' e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication).trans hδ
  have projection_preserves_inverse : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (h_closeness_mono (projection_preserves_inverse (le_max_left _ _)) hF)
  have e2 := h2 E (hE.mono (le_max_right _ _)) F (h_closeness_mono (projection_preserves_inverse (le_max_right _ _)) hF)
  have hk : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.beta_pos_x
    have e : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
      rw [← mul_inv, ← pow_succ]
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    have h_coeff_eq_5 : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 2 * (E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹))
        = 2 * E.Z⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds

end
