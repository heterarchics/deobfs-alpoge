module
public import Proofs.fiberwise_module_lift
public import Proofs.galois_field_decomposition
public import Proofs.decomposition_approximation
public import Proofs.energy_residual_bounds
public import Proofs.eigenvalue_count_regulator_bounds
public import Proofs.component_pairing_vanishing
public import Proofs.stabilizer_distance_bound
public import Proofs.entropy_norm_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.weighted_sum_inequalities.filtration_convolution_bound_2

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem filtration_convolution_bound : ∀ infinite_place_coefficient_data : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ (Θ : ι → bounded_measurable_function L) (s : ℝ≥0), (∀ b, bounded_measurable_function.is_pull_family E.g m (Θ b)) → s ≤ 1 →
    ∀ f : κ → quotient_valid_sections L, (∀ b τ j, main_structure_spectral_character_approximation.fiberwise_sum block_diagonal_matrix_house_bound_infrastructure f b τ j ≤ m) →
      (E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle).step_mean = 0 ∧
      norm_from_origin (E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ≤ E.Z ^ (infinite_place_coefficient_data + 2) ∧
      (E.product_construction_diophantine_approximation_main_10 Θ (fun _ => q') full_theorem_hypotheses_bundle ⊞₂ s • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle).step_mean = 0 ∧
      norm_from_origin (E.product_construction_diophantine_approximation_main_10 Θ (fun _ => q') full_theorem_hypotheses_bundle ⊞₂ s • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ≤ E.Z ^ (infinite_place_coefficient_data + 2) := by
  intro infinite_place_coefficient_data
  obtain ⟨cn, hn⟩ := exists_multi_dimensional_residual_bound (L := L) infinite_place_coefficient_data
  refine ⟨cn, ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF Θ s h_main_implication_2 hs1 f h_reindex
  have hU := (spectral_character_approximation.approximation_decomposition_bounds.sum_elim_family_construction E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF).1
  obtain ⟨hm1, witt_map_eq, -, h_bound_116, -, h_last_condition, -, -, h_tau_result, -, -, -⟩ := id hF
  have hUp : uniform_random_variable (shifted_pair (fun o b => full_theorem_hypotheses_bundle b o) (fun o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o)) := hU
  have hUT := uniform_random_variable.fst_2 hUp
  have hUT' := uniform_random_variable.snd hUp
  have b_in_k0 : ∀ b, uniform_random_variable (full_theorem_hypotheses_bundle b) := fun b => uniform_random_variable.stab_one hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast witt_map_eq.trans E.z_le_sc_n
  have h_param_size_bounds_2 : ∀ b, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (main_structure_spectral_character_approximation.fiberwise_sum block_diagonal_matrix_house_bound_infrastructure f b)) q' := fun b =>
    bounded_multiplicity_implies_counting (E := E) (main_structure_spectral_character_approximation.fiberwise_sum block_diagonal_matrix_house_bound_infrastructure f b) (h_reindex b) hm1 hmn witt_map_eq h_tau_result
  have h_equivariant_perm : ∀ b, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (E.mk_word (main_structure_spectral_character_approximation.fiberwise_sum block_diagonal_matrix_house_bound_infrastructure f b)) := fun b =>
    ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (h_param_size_bounds_2 b).2.2.2.1⟩
  have exp_lower_bound : ∀ b, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_main_implication_2 b⟩
  have hloc : Loc (fun o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o) := hUT'.1
  have h_norm_convergence : is_nonpositive_on_special_set (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := loc_implies_of_construction hloc
  have hNB : is_nonpositive_on_special_set (E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.stabilizer_and_nonnegativity_preservation.independent_sum_preserves_condition E.w Finset.univ _ fun b => E.ℛ.apply_satisfies (full_theorem_hypotheses_bundle b) (h_equivariant_perm b) h_tau_result (b_in_k0 b)
  have h_lattice_norm_bound : is_nonpositive_on_special_set (E.product_construction_diophantine_approximation_main_10 Θ (fun _ => q') full_theorem_hypotheses_bundle) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.stabilizer_and_nonnegativity_preservation.independent_sum_preserves_condition E.w Finset.univ _ fun b => E.ℛ.apply_satisfies (full_theorem_hypotheses_bundle b) (exp_lower_bound b) h_tau_result (b_in_k0 b)
  have monomial_in_a := spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound.component_vanishing_pairing.component_vanishes_component_vanishing_pairing E.w.toExt h_norm_convergence
  have h_abs_m_bound := spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound.component_vanishing_pairing.component_vanishes_component_vanishing_pairing E.w.toExt hNB
  have h_m_le_theta := spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound.component_vanishing_pairing.component_vanishes_component_vanishing_pairing E.w.toExt h_lattice_norm_bound
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_set_eq_2 : (1 : ℝ) ≤ E.Z ^ infinite_place_coefficient_data := one_le_pow₀ jac_det_field
  have h_norm_sq_eq : norm_from_origin (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ^ 2 = E.entropy_bound_diophantine_approximation_main_10 κ q := by
    rw [show E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle = kernel_quotient_path_construction E.w.W (fun o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o) from rfl,
      residual_squared_equals_log_card E _ hUT', main_structure_spectral_character_approximation.entropy_bound_diophantine_approximation_main_10, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have h_analytic_4 : norm_from_origin (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ≤ E.Z ^ infinite_place_coefficient_data := by
    have h2 : norm_from_origin (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ^ 2 ≤ (E.Z ^ infinite_place_coefficient_data) ^ 2 := by
      rw [h_norm_sq_eq]; nlinarith
    nlinarith
  have h_norm_bound : norm_from_origin (s • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ≤ E.Z ^ infinite_place_coefficient_data := by
    rw [normed_smul_metric_space.norm_smul_nnreal]
    have h0 : 0 ≤ norm_from_origin (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := norm_nonneg_normed_cone_structure_3 _
    calc (s : ℝ) * norm_from_origin (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ≤ 1 * norm_from_origin (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) h0
      _ ≤ E.Z ^ infinite_place_coefficient_data := by rw [one_mul]; exact h_analytic_4
  have hnB : norm_from_origin (E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle) ≤ E.Z ^ (infinite_place_coefficient_data + 1) :=
    hn E hE m (fun b => E.mk_word (main_structure_spectral_character_approximation.fiberwise_sum block_diagonal_matrix_house_bound_infrastructure f b)) (fun _ => q') full_theorem_hypotheses_bundle h_bound_116 h_param_size_bounds_2 b_in_k0
  have n_le_theta : norm_from_origin (E.product_construction_diophantine_approximation_main_10 Θ (fun _ => q') full_theorem_hypotheses_bundle) ≤ E.Z ^ (infinite_place_coefficient_data + 1) :=
    hn E hE m Θ (fun _ => q') full_theorem_hypotheses_bundle h_bound_116 (fun b => ⟨hm1, hmn, witt_map_eq, h_main_implication_2 b, h_tau_result⟩) b_in_k0
  have hsum : E.Z ^ (infinite_place_coefficient_data + 1) + E.Z ^ infinite_place_coefficient_data ≤ E.Z ^ (infinite_place_coefficient_data + 2) := by
    have e : E.Z ^ (infinite_place_coefficient_data + 2) - (E.Z ^ (infinite_place_coefficient_data + 1) + E.Z ^ infinite_place_coefficient_data) = E.Z ^ infinite_place_coefficient_data * (E.Z * (E.Z - 1) - 1) := by ring
    have lam_ge_hundred : (100 : ℝ) ≤ E.Z := E.lower_bound_z
    have : 0 ≤ E.Z ^ infinite_place_coefficient_data * (E.Z * (E.Z - 1) - 1) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, h_abs_m_bound, monomial_in_a, add_zero]
  · exact (additive_combinatorics_sieve.sieve_entropy_norm_bounds.subadditivity_of_seminorm _ _).trans ((add_le_add hnB h_analytic_4).trans hsum)
  · rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h_m_le_theta, monomial_in_a, mul_zero, add_zero]
  · exact (additive_combinatorics_sieve.sieve_entropy_norm_bounds.subadditivity_of_seminorm _ _).trans ((add_le_add n_le_theta h_norm_bound).trans hsum)

end spectral_character_approximation.weighted_sum_inequalities.filtration_convolution_bound_2

end
