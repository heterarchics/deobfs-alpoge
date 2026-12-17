module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.bijective_action_lattice_bound
public import Proofs.filter_construction_orthogonality
public import Proofs.large_main_lemma
public import Proofs.monotone_error_bounds
public import Proofs.parametric_existence_bounds
public import Proofs.parametric_existence_threshold

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.approximation_counting_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.Filter

open Classical

theorem main_counting_estimate_approximation_counting_estimates (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (sign_order_encard_bounds : ℕ) (D R o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → exponential_growth_condition η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ sign_order_encard_bounds →
    (sign_order_encard_bounds : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    zmod_equidistribution_main.sieve_condition sc →
    ∀ S : approximation_data_structure_sieve_construction_estimates w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.field_sieve_data sc Q₁ ((grid_function_type.exists_J_prime_halved (g a)).iterative_join h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      Le (zmod_shift_add (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (scaled_combination_filter (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (lift_box_element r (approximation_data_field_sieve_construction.iInf_mem_x fun a => (J a).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
        (scaled_combination_filter (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds fun v =>
      sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (lift_box_element r S.st.y))
        ((C * r * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨e1, hA⟩ := main_parametric_existence_and_error_bounds.main_lemma_large hH hT
  obtain ⟨e2, hB⟩ := main_parametric_existence_and_error_bounds.main_lower_bound_existence_main_parametric_existence_and_error_bounds hH hT
  obtain ⟨eval_rename_sum_inr_eq_aeval_map, hF⟩ := main_parametric_existence_and_error_bounds.main_existence_result_main_parametric_existence_and_error_bounds hH hT
  obtain ⟨bounded_rational_projection_from_linear_map, hG⟩ := main_parametric_existence_and_error_bounds.defect_term_definition hH hT
  refine ⟨max e1 (max e2 (max eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map)), fun ce hce => ?_⟩
  obtain ⟨C1, hA⟩ := hA ce (by omega)
  obtain ⟨galois_ring_of_integers, hB⟩ := hB ce (by omega)
  obtain ⟨ring_hom_commutes, hF⟩ := hF ce (by omega)
  obtain ⟨nonarchimedean_absval_properties, hG⟩ := hG ce (by omega)
  refine ⟨max C1 (max galois_ring_of_integers (max ring_hom_commutes nonarchimedean_absval_properties)), fun C hC A => ?_⟩
  obtain ⟨c1, hA⟩ := hA C (le_trans (le_max_left _ _) hC) A
  obtain ⟨c2, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC) A
  obtain ⟨matrix_divisibility_implies_subspace_preservation, hF⟩ := hF C (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  obtain ⟨four_element_fin_vector, hG⟩ := hG C (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  refine ⟨max c1 (max c2 (max matrix_divisibility_implies_subspace_preservation four_element_fin_vector)), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ sign_order_encard_bounds D R o ε U δ graded_ring_inst matrix_reduction hr1 hrm hmn h_intro_ctx hη eta_bound hq log_two_le_theta_2 hq' h_remaining_23 h_extra_15 hε0 epsilon_minus_one_mem hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image h_delta_nonneg_3 extension_defect threshold_bound_indexing_construction h_omega_tendsto S Q₀ Q₁ _ _ h_log_height_nonneg_2 h_q_plus_one_bound h_order_preserving h_main_5 hypothesis_10 h_kernel_nonzero J R' choose_r_prime h_r_prime_ge_two
  have extended_node_to_base := fun v boolean_component_weight => hA c (by omega) Θ B x w sc h η m r σ₀ g q q' sign_order_encard_bounds D R o ε U δ graded_ring_inst matrix_reduction hr1 hrm hmn h_intro_ctx hη eta_bound hq log_two_le_theta_2 hq' h_remaining_23 h_extra_15 hε0 epsilon_minus_one_mem hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image h_delta_nonneg_3 extension_defect threshold_bound_indexing_construction h_omega_tendsto S Q₀ Q₁ h_log_height_nonneg_2 h_q_plus_one_bound h_order_preserving h_main_5 hypothesis_10 h_kernel_nonzero J R' choose_r_prime h_r_prime_ge_two v boolean_component_weight
  have h_ideal_vanishes := fun v boolean_component_weight => hB c (by omega) Θ B x w sc h η m r σ₀ g q q' sign_order_encard_bounds D R o ε U δ graded_ring_inst matrix_reduction hr1 hrm hmn h_intro_ctx hη eta_bound hq log_two_le_theta_2 hq' h_remaining_23 h_extra_15 hε0 epsilon_minus_one_mem hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image h_delta_nonneg_3 extension_defect threshold_bound_indexing_construction h_omega_tendsto S Q₀ Q₁ h_log_height_nonneg_2 h_q_plus_one_bound h_order_preserving h_main_5 hypothesis_10 h_kernel_nonzero J R' choose_r_prime h_r_prime_ge_two v boolean_component_weight
  have h_final_bound_6 := fun v boolean_component_weight => hF c (by omega) Θ B x w sc h η m r σ₀ g q q' sign_order_encard_bounds D R o ε U δ graded_ring_inst matrix_reduction hr1 hrm hmn h_intro_ctx hη eta_bound hq log_two_le_theta_2 hq' h_remaining_23 h_extra_15 hε0 epsilon_minus_one_mem hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image h_delta_nonneg_3 extension_defect threshold_bound_indexing_construction h_omega_tendsto S Q₀ Q₁ h_log_height_nonneg_2 h_q_plus_one_bound h_order_preserving h_main_5 hypothesis_10 h_kernel_nonzero J R' choose_r_prime h_r_prime_ge_two v boolean_component_weight
  have h_t_bound_4 := hG c (by omega) Θ B x w sc h η m r σ₀ g q q' sign_order_encard_bounds D R o ε U δ graded_ring_inst matrix_reduction hr1 hrm hmn h_intro_ctx hη eta_bound hq log_two_le_theta_2 hq' h_remaining_23 h_extra_15 hε0 epsilon_minus_one_mem hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image h_delta_nonneg_3 extension_defect threshold_bound_indexing_construction h_omega_tendsto S Q₀ Q₁ h_log_height_nonneg_2 h_q_plus_one_bound h_order_preserving h_main_5 hypothesis_10 h_kernel_nonzero J R' choose_r_prime h_r_prime_ge_two
  have prime_avoid_divisibility : ∀ i : Fin 3, example_values i = some (-1) ∨ example_values i = some (-2) ∨ example_values i = none := by
    intro i
    fin_cases i <;> simp [example_values]
  have h_t_pos_2 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) h_omega_tendsto.1
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := lt_of_lt_of_le (pow_pos h_t_pos_2 c) graded_ring_inst.t_pow_le_h
  have hϖ : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have existence_special_eigenvector : good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  unfold scaled_combination_filter
  refine spectral_character_approximation.matrix_word_data.le_monotone_in_delta (spectral_character_approximation.matrix_word_data.smul_le_mono (spectral_character_approximation.matrix_word_data.lattice_distance_bound_predicate_height_bounds fin3_embedding_injective existence_special_eigenvector (by norm_num) hϖ
    (fun i => extended_node_to_base (example_values i) (prime_avoid_divisibility i)) (fun i => h_ideal_vanishes (example_values i) (prime_avoid_divisibility i))
    (fun i => h_final_bound_6 (example_values i) (prime_avoid_divisibility i))) 3) ?_
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [h3, add_mul]
  linarith

end spectral_character_approximation.sieve_construction_estimates.approximation_counting_estimates
