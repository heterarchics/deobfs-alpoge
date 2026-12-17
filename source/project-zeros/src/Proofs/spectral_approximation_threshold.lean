module

public import Proofs.diophantine_rational_approx
public import Proofs.auxiliary_parameter_existence
public import Proofs.diophantine_approx_variety
public import Proofs.rational_approximation_bounds_9
public import Proofs.rational_approximation_sum_3
public import Proofs.cut_decomposition_support
public import Proofs.deep_analytic_bound
public import Proofs.large_param_existence_2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem full_sieve_construction.feasible_set_def (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
    let δ : ℝ := (tendsto_to_zero_transverse_tendsto.x * (1 + average_gap R.dense_embedding R.supp))⁻¹
    ∃ yp y_coord y2 : tendsto_to_zero_transverse_tendsto.w.W.M.F,
      (tendsto_to_zero_transverse_tendsto.w.IsRat yp (R.Z ^ 20) (tendsto_to_zero_transverse_tendsto.D + tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h) ∧ norm_from_origin (proj_onto_set yp) ≤ δ ∧
        dist yp (R.construct_height_function X) ≤ tendsto_to_zero_transverse_tendsto.x ^ (-11 : ℝ) * Real.sqrt (tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.I) * Real.log tendsto_to_zero_transverse_tendsto.x) ∧
      (tendsto_to_zero_transverse_tendsto.w.IsRat y_coord (R.Z ^ 20) (tendsto_to_zero_transverse_tendsto.h / tendsto_to_zero_transverse_tendsto.x) ∧ norm_from_origin (proj_onto_set y_coord) ≤ δ ∧ dist y_coord (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ≤ (R.sc'.T)⁻¹) ∧
      (tendsto_to_zero_transverse_tendsto.w.IsRat y2 (R.Z ^ 20) (tendsto_to_zero_transverse_tendsto.h / tendsto_to_zero_transverse_tendsto.x) ∧ norm_from_origin (proj_onto_set y2) ≤ δ ∧
        dist y2 ((tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal • R.zmod_two X full_theorem_hypotheses_bundle) ≤ (R.sc'.T)⁻¹) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := rational_approximation_existence_2.diophantine_approximation_bound_rational_approximation_existence_3 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := rational_approximation_existence_2.diophantine_approximation_on_variety hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := rational_approximation_existence_2.existence_of_auxiliary_parameters (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := rational_approximation_existence_2.main_rat_approximation_existence (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_witness_20, h₅⟩ := rational_approximation_existence_2.deep_analytic_bound (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ (max c₂ (max c₃ (max c₄ h_witness_20)))) c₆, ?_⟩
  intro threshold_n hc₀ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  have hc := le_trans (le_max_left _ _) hc₀
  have c6_ne_zero : c₆ ≤ threshold_n := le_trans (le_max_right _ _) hc₀
  have hc₁ : c₁ ≤ threshold_n := le_trans (le_max_left _ _) hc
  have hc₂ : c₂ ≤ threshold_n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ threshold_n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc
  have hc₄ : c₄ ≤ threshold_n := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  have h_model_bounded : h_witness_20 ≤ threshold_n := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  obtain ⟨x₁, k₁⟩ := h₁ threshold_n hc₁ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, k₂⟩ := h₂ threshold_n hc₂ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₃, k₃⟩ := h₃ threshold_n hc₃ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₄, k₄⟩ := h₄ threshold_n hc₄ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₅, h5_witness⟩ := h₅ threshold_n h_model_bounded scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₆, h_coord_height⟩ := h₆ threshold_n c6_ne_zero scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max 1 (max x₁ (max x₂ (max x₃ (max x₄ x₅))))) x₆, ?_⟩
  intro tendsto_to_zero_transverse_tendsto R hx₀ X full_theorem_hypotheses_bundle h_encard_le δ
  have hx := le_trans (le_max_left _ _) hx₀
  have h_x6_le_x : x₆ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx₀
  have hxs : max x₁ (max x₂ (max x₃ (max x₄ x₅))) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  have hx₁ : x₁ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) hxs
  have hx₂ : x₂ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxs
  have hx₃ : x₃ ≤ tendsto_to_zero_transverse_tendsto.x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hxs
  have integral_point_val : x₄ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  have x_le_closure : x₅ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.prime_q.ne_zero⟩
  obtain ⟨witness_closure, h_closure_4, h_analytic_closure_4, closure_result, h_closure_op, jac_det_field, closure_membership, hrange, h_log_height_sum, hdist, rho_cont_diff, rho_negative⟩ := k₃ tendsto_to_zero_transverse_tendsto R hx₃
  obtain ⟨extension_defect, threshold_bound_indexing_construction, hc1, norm_inv_two_complex_le_one⟩ := h5_witness tendsto_to_zero_transverse_tendsto R x_le_closure X full_theorem_hypotheses_bundle h_encard_le
  obtain ⟨-, -, -, hT, hA, -⟩ := h_coord_height tendsto_to_zero_transverse_tendsto R h_x6_le_x
  obtain ⟨hsplit, hN, -⟩ := rational_approximation_existence_2.cut_decomposition_and_support_bound R X full_theorem_hypotheses_bundle h_encard_le hT hA
  obtain ⟨y, hyR, h_directed⟩ := k₁ tendsto_to_zero_transverse_tendsto R hx₁ X full_theorem_hypotheses_bundle h_encard_le
  obtain ⟨z, h_coord_3, h_extra_34⟩ := k₂ tendsto_to_zero_transverse_tendsto R hx₂ X full_theorem_hypotheses_bundle h_encard_le
  obtain ⟨u, h_u_in_r, h_product_bound_7, hud⟩ := rational_approximation_existence_2.rational_approximation_sum_rational_approximation_existence_3 tendsto_to_zero_transverse_tendsto.w hyR h_coord_3 jac_det_field closure_membership (hsplit ▸ hN) h_directed h_extra_34 witness_closure h_closure_4
  obtain ⟨y_coord, h_coeff_bounded_2, hAn, normalized_cross_term⟩ := k₄ tendsto_to_zero_transverse_tendsto R integral_point_val (rational_approximation_existence_2.poincare_section_data R X full_theorem_hypotheses_bundle) extension_defect hc1 1 le_rfl jac_det_field (rational_approximation_existence_2.reciprocal_x_times_one_plus_weighted_order R)
    closure_result h_closure_op
  obtain ⟨y2, mul_bound, h2n, h_derivation_kernel⟩ := k₄ tendsto_to_zero_transverse_tendsto R integral_point_val (rational_approximation_existence_2.paired_component_map R X full_theorem_hypotheses_bundle) threshold_bound_indexing_construction norm_inv_two_complex_le_one ((tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal) rho_cont_diff rho_negative
    (rational_approximation_existence_2.reciprocal_x_times_one_plus_weighted_order R) closure_result h_closure_op
  refine ⟨u, y_coord, y2, ⟨?_, ?_, ?_⟩, ⟨?_, hAn, ?_⟩, ⟨?_, h2n, h_derivation_kernel⟩⟩
  · refine additive_combinatorics_sieve.Field.Ext.IsRat.mono h_u_in_r hrange ?_
    linarith
  · exact le_trans h_product_bound_7 h_analytic_closure_4
  · rw [hsplit]; exact le_trans hud hdist
  · exact h_coeff_bounded_2
  · rw [one_smul] at normalized_cross_term; exact normalized_cross_term
  · exact mul_bound

end spectral_character_approximation
