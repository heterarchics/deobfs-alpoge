module

public import Proofs.bilinear_form_subadditivity_2
public import Proofs.norm_subadditivity_decay
public import Proofs.field_decay_bound
public import Proofs.measurable_filtration_bounds
public import Proofs.corrected_difference_universality

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem energy_increment_lower_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.B (E.S.base_point (F.u)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.base_point (F.u ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F)) := by
  intro k
  obtain ⟨κ, cs, hs⟩ := field_element_decay_and_sum_identities.filtration_convolution_bound hH
  obtain ⟨of_product, cr, hr⟩ := b_function_triangle_inequality (L := L) κ (k + 1)
  obtain ⟨eigenvalue_bracket_orthogonality, co, ho⟩ := field_element_decay_and_sum_identities.main_inequality_decay hH (of_product + 1)
  obtain ⟨cp, hp⟩ := field_element_decay_and_sum_identities.u0_lower_bound hH (of_product + 1)
  obtain ⟨cl, hl⟩ := field_element_decay_and_sum_identities.sc_bound_coefficient hH (k + 1)
  refine ⟨eigenvalue_bracket_orthogonality, cs + cr + co + cp + cl, ?_⟩
  intro E hE F hR
  obtain ⟨hy0, h_y_pow_ne_zero, hu0, h_product_bound_7, hw0, hwn⟩ := hs E (hE.mono (by omega)) F
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have hb : 0 < E.g.β := E.g.beta_pos_x
  have ho' := ho E (hE.mono (by omega)) F hR
  have hp' := hp E (hE.mono (by omega)) F
  have hl' := hl E (hE.mono (by omega)) F
  have h_char_eval : 2 * E.Z⁻¹ ≤ 1 := by
    calc 2 * E.Z⁻¹ = 2 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one h_z_nonneg]; linarith
  have h2 : 2 * (E.Z ^ (of_product + 1))⁻¹ ≤ (E.Z ^ of_product)⁻¹ := by
    have hi : 0 ≤ (E.Z ^ of_product)⁻¹ := inv_nonneg.2 (pow_nonneg h_z_nonneg.le _)
    calc 2 * (E.Z ^ (of_product + 1))⁻¹ = (E.Z ^ of_product)⁻¹ * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.Z ^ of_product)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_char_eval hi
      _ = (E.Z ^ of_product)⁻¹ := mul_one _
  have h_ih_result_2 : inner_product_form (E.S.residual_map (field_element_decay_and_sum_identities.u₀ F)) (E.S.residual_map (field_element_decay_and_sum_identities.def_field_element_decay_and_sum_identities F)) - inner_product_form (field_element_decay_and_sum_identities.u₀ F) (field_element_decay_and_sum_identities.def_field_element_decay_and_sum_identities F) ≤
      (E.Z ^ of_product)⁻¹ := by linarith
  have ball_bounded_prop := hr E (hE.mono (by omega)) F.B (field_element_decay_and_sum_identities.u₀ F) (field_element_decay_and_sum_identities.def_field_element_decay_and_sum_identities F) hy0 hu0 hw0 h_y_pow_ne_zero h_product_bound_7 hwn h_ih_result_2
  rw [field_element_decay_and_sum_identities.A_times_sum_identity, ← field_element_decay_and_sum_identities.u_expansion] at ball_bounded_prop
  have h_sum_bound_3 : E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hi : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hb.le (inv_nonneg.2 (pow_nonneg h_z_nonneg.le _))
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 = (E.g.β * (E.Z ^ k)⁻¹) * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left h_char_eval hi
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds

end
