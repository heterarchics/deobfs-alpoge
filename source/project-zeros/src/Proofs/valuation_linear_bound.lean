module

public import Proofs.combined_shifted_map_entropy
public import Proofs.decomposition_approximation
public import Proofs.energy_residual_bounds
public import Proofs.component_pairing_vanishing
public import Proofs.galois_approximation_lipschitz
public import Proofs.norm_triangle_sieve
public import Proofs.coboundary_entropy

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.approximation_decomposition_bounds.valuation_difference_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem filtration_convolution_bound : ∀ infinite_place_coefficient_data : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ (Θ : ι → bounded_measurable_function L) (s : ℝ), (∀ b, bounded_measurable_function.is_pull_family E.g m (Θ b)) → s ≤ E.A →
    ∀ (a : bounded_measurable_function L) (k₁ : κ), E.parameter_size_constraints_complexity_degree_bounds m a q →
      (E.ℛ.sieve_map_definition a q (X k₁)).step_mean = 0 ∧ norm_from_origin (E.ℛ.sieve_map_definition a q (X k₁)) ≤ E.Z ^ (infinite_place_coefficient_data + 2) ∧
      (E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁)).step_mean = 0 ∧ norm_from_origin (E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁)) ≤ E.Z ^ (infinite_place_coefficient_data + 2) ∧
      (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
          (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle).step_mean = 0 ∧
      norm_from_origin (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
                       (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ≤ E.Z ^ (infinite_place_coefficient_data + 2) := by
  intro infinite_place_coefficient_data
  obtain ⟨c1, h1⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.exists_uniform_residual_bound (L := L)
  refine ⟨c1, ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF Θ s h_main_implication_2 hsA a k₁ h_good_regime
  have vars_subset_s := spectral_character_approximation.approximation_decomposition_bounds.sum_elim_family_construction E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF
  obtain ⟨hm1, witt_map_eq, hU, hι, -, h_bounded_scaling_eq, -, h_a_le_bound, h_witt_cong, -, -, -⟩ := hF
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have one_le_exp_beta : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ analytic_approx) E.beta_T_bounds.1.2.2.2.1
  have h_poly_coeff_nonneg : (0 : ℝ) < (E.A : ℝ) := by
    rw [main_structure_spectral_character_approximation.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) h_z_nonneg.le)]
    exact mul_pos (by linarith) h_z_nonneg
  have hUX : uniform_random_variable (fun o k => X k o) :=
    independent_family_measure.indep_fst (E := fun o k => X k o) (E' := fun o b => full_theorem_hypotheses_bundle b o) hU
  have h_proper_analytic_19 : uniform_random_variable (fun o b => full_theorem_hypotheses_bundle b o) :=
    independent_family_measure.pair_independent_snd (E := fun o k => X k o) (E' := fun o b => full_theorem_hypotheses_bundle b o) hU
  have four_k_eq : uniform_random_variable (X k₁) := (indep_pi_iff.mp hUX).1 k₁
  have h_witness_59 : ∀ b, uniform_random_variable (full_theorem_hypotheses_bundle b) := (indep_pi_iff.mp h_proper_analytic_19).1
  have h_val_bound_6 : uniform_random_variable (fun o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o) :=
    independent_family_measure.pair_independent_snd (E := fun o b => full_theorem_hypotheses_bundle b o) (E' := fun o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o) vars_subset_s.1
  have hn : m ≤ E.sc.n := h_good_regime.2.1
  have last_component_8 : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hm1, hn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_good_regime.2.2.2.1⟩
  have exp_lower_bound : ∀ b, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (Θ b) := fun b => ⟨hm1, hn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_main_implication_2 b⟩
  have param_size_degree_bound : E.parameter_size_constraints_complexity_degree_bounds m (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q := ⟨hm1, hn, witt_map_eq, h_main_implication_2 _, h_a_le_bound⟩
  have h_step_mean_zero_21 : ∀ {x : E.w.W.M.F}, is_nonpositive_on_special_set x → x.step_mean = 0 := fun hx =>
    spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound.component_vanishing_pairing.component_vanishes_component_vanishing_pairing E.w.toExt hx
  have h_red : ∀ {a' : bounded_measurable_function L} {q₀ : ℕ} [NeZero q₀] {Y : product_finite_type → vec_mod_q E.w.D q₀}, E.parameter_size_constraints_complexity_degree_bounds m a' q₀ → uniform_random_variable Y →
      norm_from_origin (E.ℛ.sieve_map_definition a' q₀ Y) ≤ E.Z := by
    intro a' q₀ _ Y hf hY
    have h := h1 E hE m q₀ a' Y hf hY
    nlinarith [h, h_z_nonneg, entropy_decomposition_determinant.normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (E.ℛ.sieve_map_definition a' q₀ Y)]
  have h_le_to_nat : E.Z ≤ E.Z ^ (infinite_place_coefficient_data + 2) := le_self_pow₀ jac_det_field (by omega)
  have height_eq_one_when_in_ring : (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal']
    exact max_le ((div_le_one h_poly_coeff_nonneg).2 hsA) zero_le_one
  have h_step_mean_zero_19 : (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle).step_mean = 0 := additive_combinatorics_sieve.localized_coboundary_vanishes E.w.W h_val_bound_6.1
  have norm_from_origin_bound_3 : norm_from_origin (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ≤ E.Z ^ infinite_place_coefficient_data := by
    have h := spectral_character_approximation.main_structure_spectral_character_approximation.residual_squared_equals_log_card E (fun o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o) h_val_bound_6
    have hcard : Real.log (Fintype.card (κ → vec_mod_q E.w.D q)) = E.entropy_bound_diophantine_approximation_main_10 κ q := by
      rw [spectral_character_approximation.main_structure_spectral_character_approximation.entropy_bound_diophantine_approximation_main_10]
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    have h' : norm_from_origin (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ^ 2 ≤ E.Z ^ infinite_place_coefficient_data := by
      have e : norm_from_origin (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ^ 2 = E.entropy_bound_diophantine_approximation_main_10 κ q := h.trans hcard
      rw [e]; exact h_bounded_scaling_eq
    have h_one_le_pow_25 : (1 : ℝ) ≤ E.Z ^ infinite_place_coefficient_data := one_le_pow₀ jac_det_field
    nlinarith [h', entropy_decomposition_determinant.normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)]
  have main_result_assembled_ultrametric_germ_davenport : (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b))).step_mean = 0 := by
    rw [additive_combinatorics_sieve.Field.field_galois_approximation.sum_zero_mean (h := E.w.tomasking_structure)]
    exact Finset.sum_eq_zero fun b _ => h_step_mean_zero_21 (E.ℛ.apply_satisfies (full_theorem_hypotheses_bundle b) (exp_lower_bound b) h_witt_cong (h_witness_59 b))
  have number_field_height_bound_main : norm_from_origin (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b))) ≤
      (Fintype.card ι : ℝ) * E.Z := by
    calc norm_from_origin (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)))
          ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁), norm_from_origin (E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) :=
          additive_combinatorics_sieve.Field.field_galois_approximation.norm_triangle_and_sieve_bound.subadditivity_of_weight E.w _ _
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁), E.Z :=
          Finset.sum_le_sum fun b _ => h_red ⟨hm1, hn, witt_map_eq, h_main_implication_2 b, h_witt_cong⟩ (h_witness_59 b)
      _ = ((Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁).card : ℝ) * E.Z := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * E.Z := by
          refine mul_le_mul_of_nonneg_right ?_ h_z_nonneg.le
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  refine ⟨h_step_mean_zero_21 (E.ℛ.apply_satisfies (X k₁) last_component_8 h_a_le_bound four_k_eq), (h_red h_good_regime four_k_eq).trans h_le_to_nat,
    h_step_mean_zero_21 (E.ℛ.apply_satisfies (X k₁) (exp_lower_bound _) h_a_le_bound four_k_eq), (h_red param_size_degree_bound four_k_eq).trans h_le_to_nat, ?_, ?_⟩
  · rw [entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, main_result_assembled_ultrametric_germ_davenport, h_step_mean_zero_19]
    simp
  · have aeval_homogeneous_scaling_span_integrality_transcendence : norm_from_origin ((s / (E.A : ℝ)).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ≤ E.Z ^ infinite_place_coefficient_data := by
      rw [entropy_decomposition_determinant.normed_smul_metric_space.norm_smul_nnreal]
      calc (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) * norm_from_origin (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ≤ 1 * E.Z ^ infinite_place_coefficient_data :=
            mul_le_mul height_eq_one_when_in_ring norm_from_origin_bound_3 (entropy_decomposition_determinant.normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) zero_le_one
        _ = E.Z ^ infinite_place_coefficient_data := one_mul _
    have distance_triangle_ineq : ∀ x y : E.w.W.M.F, norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
      intro x y
      have h := entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz x y 0 0
      rw [entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right] at h
      exact h
    have h_transform_inv_cancel : E.Z + 1 ≤ E.Z * E.Z := by nlinarith [E.lower_bound_z]
    have house_pow_le_pow_house : E.Z ^ (infinite_place_coefficient_data + 2) = E.Z ^ infinite_place_coefficient_data * (E.Z * E.Z) := by ring
    have hP0 : (0 : ℝ) ≤ E.Z ^ infinite_place_coefficient_data := pow_nonneg h_z_nonneg.le _
    calc _ ≤ _ := distance_triangle_ineq _ _
      _ ≤ (Fintype.card ι : ℝ) * E.Z + E.Z ^ infinite_place_coefficient_data := add_le_add number_field_height_bound_main aeval_homogeneous_scaling_span_integrality_transcendence
      _ ≤ E.Z ^ infinite_place_coefficient_data * E.Z + E.Z ^ infinite_place_coefficient_data := by nlinarith [hι, h_z_nonneg]
      _ = E.Z ^ infinite_place_coefficient_data * (E.Z + 1) := by ring
      _ ≤ E.Z ^ infinite_place_coefficient_data * (E.Z * E.Z) := mul_le_mul_of_nonneg_left h_transform_inv_cancel hP0
      _ = E.Z ^ (infinite_place_coefficient_data + 2) := house_pow_le_pow_house.symm

end spectral_character_approximation.approximation_decomposition_bounds.valuation_difference_bounds

end
