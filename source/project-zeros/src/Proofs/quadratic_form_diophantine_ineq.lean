module

public import Proofs.filtration_measurable
public import Proofs.approximation_error_bound_12
public import Proofs.sieve_lower_bound
public import Proofs.bilinear_approximation_bound
public import Proofs.sieve_sum_inequality
public import Proofs.sieve_weighted_sum_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem quadratic_form_inequality_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, E.S.b F.Y_main (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.constant_sigma_r F.q F.X)) + (E.A : ℝ) * norm_from_origin F.Y_sum_component ^ 2 -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.S_k j) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := sieve_construction_and_bounds.approximation_error_bound_sieve_construction_and_bounds hH κ (k + 1)
  obtain ⟨c₂, h₂⟩ := sieve_construction_and_bounds.sieve_lower_bound_estimate hH κ (k + 1)
  obtain ⟨c₃, h₃⟩ := sieve_construction_and_bounds.bilinear_form_approximation_bound hH κ (k + 1)
  obtain ⟨c₄, h₄⟩ := sieve_construction_and_bounds.sieve_sum_inequality hH κ (k + 1)
  obtain ⟨h_witness_20, h₅⟩ := sieve_construction_and_bounds.sieve_weighted_sum_lower_bound_sieve_construction_and_bounds hH κ (k + 1)
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ h_witness_20))), ?_⟩
  intro E hE F hM j
  have hU := sieve_construction_and_bounds.filtration_component_measurable F j
  have e₁ := h₁ E (hE.mono (by omega)) F hM j
  have e₂ := h₂ E (hE.mono (by omega)) F hM j
  have e₃ := h₃ E (hE.mono (by omega)) F hM _ hU
  have e₄ := h₄ E (hE.mono (by omega)) F hM _ hU
  have e₅ := h₅ E (hE.mono (by omega)) F hM
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos one_point_weighted_sum_probabilistic_independence_bounds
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
