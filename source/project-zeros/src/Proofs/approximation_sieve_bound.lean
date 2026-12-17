module

public import Proofs.zmod_tuple_bijections
public import Proofs.shifted_filter_coefficients
public import Proofs.distance_bound_construction
public import Proofs.sieve_entropy_evaluation_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem main_approximation_bound_sieve_constructions_2 (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q' →
    ∀ J' : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q' α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (ξ : approximation_data_field_sieve_construction w (ultrametric_germ_davenport (κ := κ) Q')) (y : approximation_data_field_sieve_construction w (lifted_state 𝓔 N)) (δ : ℝ), Le (shift_by_integer_modulus 1) ξ y δ →
    ∀ (X : product_finite_type → lifted_state 𝓔 N) (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q'), uniform_random_variable X → uniform_random_variable B →
      inner_product_form (ξ.Y B) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) - δ * Θ ^ C -
                          zmod_equidistribution_main.sieve_decay_power sc 5 * (1 + matrix_word_data.y_common_value ξ + matrix_word_data.y_common_value y) ≤
        inner_product_form (y.Y X) ((project_shifted_filter 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X) := by
  classical
  obtain ⟨C₁, c₁, hBs⟩ := filter_coefficient_and_approximation.main_distance_bound_theorem hH
  obtain ⟨C₂, c₂, h_det_eq_2⟩ := filter_coefficient_and_approximation.main_existence_theorem_filter_coefficient_and_approximation hH
  refine ⟨max (max C₁ C₂) 4, max c₁ c₂, ?_⟩
  intro w sc g h_infimum_bound_2 ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq Q _ hQ pair_second_component J Q' _ hQ' log_q_bound_6 h_j_prime_2 J'
    ξ y δ h_measure_bound_4 X B h_det_unit h_bounded_2
  have hC₁ : C₁ ≤ max (max C₁ C₂) 4 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) 4 := le_trans (le_max_right _ _) (le_max_left _ _)
  have nonarch_absval_prop : 4 ≤ max (max C₁ C₂) 4 := le_max_right _ _
  have bs_result := hBs _ _ hC₁ (le_max_left c₁ c₂) w sc g h_infimum_bound_2 ε Θ r κ m N ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq
    Q' hQ' log_q_bound_6 J'
  have hMod := h_det_eq_2 _ _ hC₂ (le_max_right c₁ c₂) w sc g h_infimum_bound_2 ε Θ r κ m N ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq
    Q hQ pair_second_component J Q' hQ' log_q_bound_6 J'
  have h_t_lower_bound := h_infimum_bound_2.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  set G' : approximation_data_field_sieve_construction w (ultrametric_germ_davenport (κ := κ) Q') := approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with hG'
  set W' := project_shifted_filter (N := N) 𝓔 fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with hW'
  set W := project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with hW
  obtain ⟨B₀, h_indep_surj_2, h_b0_le_beta_x8⟩ := probabilistic_independence_bounds.exists_independent_rename (ultrametric_germ_davenport (κ := κ) Q') h_det_unit.1
  have h_proper_action_6 : uniform_random_variable (shifted_pair B₀ X) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_indep_surj_2, h_det_unit, h_b0_le_beta_x8⟩
  set nested_bool_fin_sum_type : product_finite_type → ultrametric_germ_davenport (κ := κ) Q' := fun o => shift_by_integer_modulus 1 (B₀ o) (X o) with hBt
  have proper_analytic_action_3 : uniform_random_variable (shifted_pair nested_bool_fin_sum_type X) := by
    let e : ultrametric_germ_davenport (κ := κ) Q' × lifted_state 𝓔 N ≃ ultrametric_germ_davenport (κ := κ) Q' × lifted_state 𝓔 N :=
      { toFun := fun p => (shift_by_integer_modulus 1 p.1 p.2, p.2)
        invFun := fun p => (shift_by_integer_modulus (-1) p.1 p.2, p.2)
        left_inv := fun p => by ext α <;> simp [shift_by_integer_modulus]
        right_inv := fun p => by ext α <;> simp [shift_by_integer_modulus] }
    exact uniform_random_variable.comp h_proper_action_6 (probabilistic_independence_bounds.equiv_is_valid e)
  have det_transpose_is_unit : uniform_random_variable nested_bool_fin_sum_type := (indep_pair_iff_probabilistic_independence_bounds_3.1 proper_analytic_action_3).1
  have h_indep_nested : Indep nested_bool_fin_sum_type X := (indep_pair_iff_probabilistic_independence_bounds_3.1 proper_analytic_action_3).2.2
  have h_conclusion : dist (ξ.Y B₀ ⊞₂ y.Y X) (ξ.Y nested_bool_fin_sum_type ⊞₂ y.Y X) ≤ δ := h_measure_bound_4.2 B₀ X h_proper_action_6
  have hδ : 0 ≤ δ := le_trans dist_nonneg h_conclusion
  set F : w.A.M.F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ with hF
  have h_apply_3 : dist (G'.Y nested_bool_fin_sum_type ⊞₂ F) (W'.Y X ⊞₂ F) ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := bs_result B₀ X h_proper_action_6
  have h_last_intro_2 : dist (W.Y X) (W'.Y X) ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := hMod X h_det_unit
  have h_rank_function : is_nonpositive_on_special_set F := loc_implies_of_construction h_indep_surj_2.1
  have stabilizer_fixed_point_4 : stabilizer_of_coloring B₀ F := W_Z_satisfies_predicate h_indep_surj_2.1
  have h_xi_holomorphic : is_nonpositive_on_special_set (ξ.Y B₀) := zero_norm_implies_special_property (A := w.A) (ξ.mean B₀ h_indep_surj_2)
  have nonpos_on_special_4 : is_nonpositive_on_special_set (ξ.Y B₀ ⊞₂ F) := by
    refine zero_norm_implies_special_property (A := w.A) ?_
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ξ.mean B₀ h_indep_surj_2, h_rank_function.step_mean, add_zero]
  have valuation_subring_matrix_transfer := (pythagorean_indep_families h_b0_le_beta_x8 h_xi_holomorphic h_rank_function nonpos_on_special_4 (ξ.fix B₀ h_indep_surj_2) stabilizer_fixed_point_4 (y.fix X h_det_unit) (W'.fix X h_det_unit)).2.1
  have lie_adjoint_and_bilinear_forms := (pythagorean_indep_families h_b0_le_beta_x8 h_xi_holomorphic h_rank_function nonpos_on_special_4 (ξ.fix B₀ h_indep_surj_2) stabilizer_fixed_point_4 (y.fix X h_det_unit) (zmod_equidistribution_main.independence_norm_misc.holds_for_zero_good_regime_eventual_bounds X)).2.1
  rw [op_zero_right, inner_zero_right_normed_cone_structure_3, add_zero] at lie_adjoint_and_bilinear_forms
  have h_nonpositive : is_nonpositive_on_special_set (ξ.Y nested_bool_fin_sum_type) := zero_norm_implies_special_property (A := w.A) (ξ.mean nested_bool_fin_sum_type det_transpose_is_unit)
  have weight_data_deriv_sum : is_nonpositive_on_special_set (G'.Y nested_bool_fin_sum_type) := zero_norm_implies_special_property (A := w.A) (G'.mean nested_bool_fin_sum_type det_transpose_is_unit)
  have h_nonpos_on_special : is_nonpositive_on_special_set (ξ.Y nested_bool_fin_sum_type ⊞₂ G'.Y nested_bool_fin_sum_type) := by
    refine zero_norm_implies_special_property (A := w.A) ?_
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ξ.mean nested_bool_fin_sum_type det_transpose_is_unit, G'.mean nested_bool_fin_sum_type det_transpose_is_unit, add_zero]
  have gaussian_sum_period_domain := (pythagorean_indep_families h_indep_nested h_nonpositive weight_data_deriv_sum h_nonpos_on_special (ξ.fix nested_bool_fin_sum_type det_transpose_is_unit) (G'.fix nested_bool_fin_sum_type det_transpose_is_unit) (y.fix X h_det_unit)
    (zmod_equidistribution_main.independence_norm_misc.holds_for_zero_good_regime_eventual_bounds X)).2.1
  rw [op_zero_right, inner_zero_right_normed_cone_structure_3, add_zero] at gaussian_sum_period_domain
  set Y := ξ.Y B₀ ⊞₂ y.Y X with hY
  have P1' : inner_product_form Y (W'.Y X ⊞₂ F) = inner_product_form (ξ.Y B₀) F + inner_product_form (y.Y X) (W'.Y X) := by
    rw [op_commutativity (W'.Y X) F]
    exact valuation_subring_matrix_transfer
  have i_two_ge_one := cross_inner_product_approx Y (G'.Y nested_bool_fin_sum_type ⊞₂ F) (W'.Y X ⊞₂ F)
  rw [P1'] at i_two_ge_one
  have alpha_plus_three_le_two_pow_i_two := additive_pairing Y (G'.Y nested_bool_fin_sum_type) F
  have index_type_d_lower_bound_one := cross_inner_product_approx (G'.Y nested_bool_fin_sum_type) Y (ξ.Y nested_bool_fin_sum_type ⊞₂ y.Y X)
  rw [inner_symm_normed_cone_structure (G'.Y nested_bool_fin_sum_type) Y, inner_symm_normed_cone_structure (G'.Y nested_bool_fin_sum_type) (ξ.Y nested_bool_fin_sum_type ⊞₂ y.Y X), gaussian_sum_period_domain] at index_type_d_lower_bound_one
  have k_times_index_type_d_bounded_by := cross_inner_product_approx (y.Y X) (W.Y X) (W'.Y X)
  have h_generic : inner_product_form (ξ.Y nested_bool_fin_sum_type) (G'.Y nested_bool_fin_sum_type) = inner_product_form (ξ.Y B) (G'.Y B) := filter_coefficient_and_approximation.pairing_independent_of_partition ξ G' nested_bool_fin_sum_type B det_transpose_is_unit h_bounded_2
  have squared_norm_bound_2 : matrix_word_data.y_common_value ξ = norm_from_origin (ξ.Y B₀) := matrix_word_data.y_common_value_witness ξ B₀ h_indep_surj_2
  have hny : matrix_word_data.y_common_value y = norm_from_origin (y.Y X) := matrix_word_data.y_common_value_witness y X h_det_unit
  have h_sep : norm_from_origin Y ≤ matrix_word_data.y_common_value ξ + matrix_word_data.y_common_value y := by
    rw [squared_norm_bound_2, hny]
    exact zmod_equidistribution_main.independence_norm_misc.norm_subadditive_norm_group_action_properties (ξ.Y B₀) (y.Y X)
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_Theta]
  have cont_diff_composed : norm_from_origin (G'.Y nested_bool_fin_sum_type) ≤ Θ ^ (max (max C₁ C₂) 4) :=
    (filter_coefficient_and_approximation.approximation_error_bound_filter_coefficient_and_approximation h_infimum_bound_2.main_hypothesis_implies_conclusion_main_hypothesis_bundle hS J' nested_bool_fin_sum_type det_transpose_is_unit).trans (pow_le_pow_right₀ h_defect_lower_bound nonarch_absval_prop)
  have hs0 : 0 ≤ matrix_word_data.y_common_value ξ + matrix_word_data.y_common_value y := by
    rw [squared_norm_bound_2, hny]
    exact add_nonneg (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := le_trans (by positivity) h_t_lower_bound
  have h_component_weight_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := Real.rpow_nonneg valuation_subring_integral _
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg valuation_subring_integral _
  have h_sum_bound_3 := filter_coefficient_and_approximation.dimension_growth_for_large_T sc h_t_lower_bound
  have choice_2_aI1_n1_le_k0_2T : norm_from_origin Y * dist (G'.Y nested_bool_fin_sum_type ⊞₂ F) (W'.Y X ⊞₂ F) ≤ (matrix_word_data.y_common_value ξ + matrix_word_data.y_common_value y) * zmod_equidistribution_main.sieve_decay_power sc 4 :=
    mul_le_mul h_sep h_apply_3 dist_nonneg hs0
  have card_le_two_pow_T : norm_from_origin (G'.Y nested_bool_fin_sum_type) * dist Y (ξ.Y nested_bool_fin_sum_type ⊞₂ y.Y X) ≤ Θ ^ (max (max C₁ C₂) 4) * δ :=
    mul_le_mul cont_diff_composed h_conclusion dist_nonneg (by positivity)
  have choice_complex_product_le : norm_from_origin (y.Y X) * dist (W.Y X) (W'.Y X) ≤ matrix_word_data.y_common_value y * zmod_equidistribution_main.sieve_decay_power sc 4 := by
    rw [hny]
    exact mul_le_mul_of_nonneg_left h_last_intro_2 (norm_nonneg_normed_cone_structure_3 _)
  have le_two_pow_T : (matrix_word_data.y_common_value ξ + matrix_word_data.y_common_value y) * (2 * zmod_equidistribution_main.sieve_decay_power sc 4) ≤ (matrix_word_data.y_common_value ξ + matrix_word_data.y_common_value y) * zmod_equidistribution_main.sieve_decay_power sc 5 :=
    mul_le_mul_of_nonneg_left h_sum_bound_3 hs0
  have poly_struct_invariance : 0 ≤ matrix_word_data.y_common_value y * zmod_equidistribution_main.sieve_decay_power sc 4 := mul_nonneg (by rw [hny]; exact norm_nonneg_normed_cone_structure_3 _) h_component_weight_3
  have p_adic_quotient_comp : 0 ≤ matrix_word_data.y_common_value ξ * zmod_equidistribution_main.sieve_decay_power sc 4 := mul_nonneg (by rw [squared_norm_bound_2]; exact norm_nonneg_normed_cone_structure_3 _) h_component_weight_3
  have a1 := abs_le.1 i_two_ge_one
  have a3 := abs_le.1 index_type_d_lower_bound_one
  have a_le_t_minus_invR_times_J_with_Q := abs_le.1 k_times_index_type_d_bounded_by
  rw [← h_generic]
  nlinarith [a1.1, a1.2, a3.1, a3.2, a_le_t_minus_invR_times_J_with_Q.1, a_le_t_minus_invR_times_J_with_Q.2]

end spectral_character_approximation.Filter
