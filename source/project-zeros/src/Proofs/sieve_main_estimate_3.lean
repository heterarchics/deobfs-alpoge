module
public import Proofs.box_approximation_construction
public import Proofs.scaled_approximation_bound
public import Proofs.structured_bound_existence
public import Proofs.locality_smoothed_measure
public import Proofs.approximation_transfer_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

theorem v_exists_c_main_estimate : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure : ℕ} [NeZero integral_fixed_point_structure],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    h_real_value ≤ Real.log integral_fixed_point_structure → Real.log integral_fixed_point_structure ≤ US →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      ∃ h_approx_field : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure (matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        corner_distance_structure (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field)
          ((total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) := by
  obtain ⟨c, hc⟩ := weighted_average_construction_2.main_approximation_existence_weighted_average_construction
  exact ⟨c, fun hN hR hlo bound_monotone_exponent J => hc hN hR hlo bound_monotone_exponent J⟩

theorem multilinear_eval_rewrite {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : large_params_struct h η β r k₀) (hr : 1 ≤ r) (i : ℕ) :
    sieve_equidistribution.scaled_weight_family (Φ := Unit) (r := ceiling_step_count β r) (2 * r : ℝ≥0) (fun b => matrix_to_function_main_approximation_existence h η β r k₀ i (b.2 : ℕ)) () =
        is_rat_approximation_projection_norm_quasirandom_bounds.weight_function_linear (ceiling_step_count β r) ((conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η)
          ((conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η) ∧
      is_rat_approximation_projection_norm_quasirandom_bounds.weight_function_linear (ceiling_step_count β r) ((conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η)
          ((conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η) =
        fun l : Fin (ceiling_step_count β r + 1) => (total_step_count β r : ℝ≥0) • (main_approximation_existence h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) (l : ℕ)).iterative_join h η := by
  have hr' : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
  have radius_bound_2 : (0 : ℝ≥0) < 2 * r := mul_pos two_pos (lt_of_lt_of_le one_pos hr')
  refine ⟨?_, ?_⟩
  · funext l j μ
    simp only [sieve_equidistribution.scaled_weight_family, matrix_to_function_main_approximation_existence, weighted_average_matrix_entry, is_rat_approximation_projection_norm_quasirandom_bounds.weight_function_linear, Pi.smul_apply, smul_eq_mul, grid_function_type.iterative_join]
    split_ifs with hμ
    · have hd : ((ceiling_step_count β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) radius_bound_2).ne'
      rw [mul_div_cancel₀ _ hd]
    · simp
  · funext l j μ
    simp only [is_rat_approximation_projection_norm_quasirandom_bounds.weight_function_linear, main_approximation_existence, grid_function_type.iterative_join, Pi.smul_apply, smul_eq_mul]
    split_ifs with hμ
    · have hρ : (total_step_count β r : ℝ≥0) ≠ 0 := by
        unfold total_step_count
        exact_mod_cast (by omega : ceiling_step_count β r + 2 * r ≠ 0)
      rw [mul_div_cancel₀ _ hρ]
    · simp

theorem v_exists_c_extended_estimate : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 → parameter_structure_modular_frame_parameters β r sc h_real_value US integral_fixed_point_structure Q →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (Φ := Φ) (β := β) (r := r) h η k₀ x).iterative_join h η),
      ∃ h_approx_field : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure (matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        corner_distance_structure (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field)
            ((total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) ∧
          (∀ v : option_int_type, corner_distance_structure (half_sum_def (Φ := Φ) (β := β) (r := r) v Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
            (approximation_data_field_sieve_construction.smul ((total_step_count β r : ℝ≥0)⁻¹)
              (sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q) v (2 * r : ℝ≥0) (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field)))
            (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)))) ∧
          ∀ i : Fin 3, approximable_by_ball (half_sum_def (Φ := Φ) (β := β) (r := r) (some (three_point_finset i)) Q
            (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (sc.G ^ 2) (2 * zmod_equidistribution_main.sieve_decay_power sc 5) := by
  obtain ⟨c₁, hc₁⟩ := v_exists_c_main_estimate
  obtain ⟨c₂, hc₂⟩ := structured_bound_constant_existence.existence_of_constant_for_structured_bound
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q _ _ hN hR hS J
  obtain ⟨h_approx_field, h_step_mean⟩ := hc₁ hN (main_hypothesis_bundle_main_sieve_estimate.mono (le_max_left _ _) hR) hS.2.1 hS.2.2.1 J
  refine ⟨h_approx_field, h_step_mean, fun v => ?_, hc₂ hN (main_hypothesis_bundle_main_sieve_estimate.mono (le_max_right _ _) hR) hS J h_approx_field h_step_mean⟩
  have hρ : ((total_step_count β r : ℕ) : ℝ) ≠ 0 := by
    have : total_step_count β r ≠ 0 := by
      unfold total_step_count
      have := hN.h_r_ge_one_2
      omega
    exact_mod_cast this
  have hn := corner_distance_structure.smul ((total_step_count β r : ℝ≥0)⁻¹) (sieve_equidistribution.transform_preserves_approximation (q' := fun _ : integral_section_main Φ β r => Q) v (2 * r : ℝ≥0) h_step_mean)
  intro X hX
  refine (hn X hX).trans (le_of_eq ?_)
  push_cast
  field_simp

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence
