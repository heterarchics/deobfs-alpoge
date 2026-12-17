module

public import Proofs.bilinear_form_subadditivity
public import Proofs.recursive_independent_sieve
public import Proofs.derivative_approximation_error
public import Proofs.height_approximation_bounds
public import Proofs.degree_approximation_error

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approx_condition_monotone_in_delta {E : main_structure_spectral_character_approximation L} {m r : ℕ} {δ δ' : ℝ} {a : bounded_measurable_function L} (h : E.closeness_condition m r δ a) (hδ : δ ≤ δ') :
    E.closeness_condition m r δ' a := by
  intro q q' _ _ X X' h1 h2 h3 h4 h5
  exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ

theorem lower_bound_on_b_difference (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.B (E.S.base_point F.sigma_plus_vertex) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.top_element_construction_elements_and_measures (E.S.base_point (E.weighted_sum_motive F.σ F.r F.X.select_vector)) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := approximation_error_and_height_bounds.subadditivity_of_bilinear_form_approximation_error_and_height_bounds hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := approximation_error_and_height_bounds.sigma_zero_H_minus_error_bound hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := approximation_error_and_height_bounds.approximation_error_bound_approximation_error_and_height_bounds hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := approximation_error_and_height_bounds.height_bound_with_sigma_term hH (k + 1)
  obtain ⟨h5_witness, h_witness_20, h₅⟩ := approximation_error_and_height_bounds.bounded_degree_approximation_approximation_error_and_height_bounds hH (k + 1)
  refine ⟨max k₁ (max k₂ (max k₃ (max k₄ h5_witness))), max c₁ (max c₂ (max c₃ (max c₄ h_witness_20))), ?_⟩
  intro E hE F hR
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos one_point_weighted_sum_probabilistic_independence_bounds
  have h_has_fderiv_2 : ∀ j, j ≤ max k₁ (max k₂ (max k₃ (max k₄ h5_witness))) → E.closeness_condition F.m F.r (E.Z ^ j)⁻¹ (E.weighted_step_function F.v) :=
    fun j hj => approx_condition_monotone_in_delta hR (inv_anti₀ (pow_pos h_z_nonneg _) (pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds hj))
  have e₁ := h₁ E (hE.mono (by omega)) F (h_has_fderiv_2 k₁ (by omega))
  have e₂ := h₂ E (hE.mono (by omega)) F (h_has_fderiv_2 k₂ (by omega))
  have e₃ := h₃ E (hE.mono (by omega)) F (h_has_fderiv_2 k₃ (by omega))
  have e₄ := h₄ E (hE.mono (by omega)) F (h_has_fderiv_2 k₄ (by omega))
  have e₅ := h₅ E (hE.mono (by omega)) F (h_has_fderiv_2 h5_witness (by omega))
  have v_le_bound_expr : 5 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_set_eq_2 : (0 : ℝ) < E.Z ^ k := pow_pos h_z_nonneg k
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    have h5 : 5 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_z_nonneg]
      linarith [E.lower_bound_z]
    calc (E.Z ^ k)⁻¹ * (5 * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr h_set_eq_2.le)
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have hβ : E.g.β * (5 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_left v_le_bound_expr E.g.beta_pos_x.le
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
