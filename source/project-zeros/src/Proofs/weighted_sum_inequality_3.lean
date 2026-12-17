module
public import Proofs.combined_shifted_map_entropy
public import Proofs.galois_field_decomposition
public import Proofs.torsion_bilinear_disjoint
public import Proofs.decomposition_approximation
public import Proofs.bilinear_form_subadditivity_2
public import Proofs.entropy_diophantine_bound
public import Proofs.eigenvalue_count_regulator_bounds
public import Proofs.filtration_convolution_bound
public import Proofs.lattice_projection_approximation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.weighted_sum_inequalities

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem partial_sum_bound_weighted_sum_inequalities_3 {ι κ : Type} [Fintype κ] [DecidableEq ι] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (f : κ → quotient_valid_sections L) (m : ℕ)
    (hf : ∀ k τ j, f k τ j ≤ m)
    (hd : ∀ k k', k ≠ k' → block_diagonal_matrix_house_bound_infrastructure k = block_diagonal_matrix_house_bound_infrastructure k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (b : ι) (τ) (j) :
    main_structure_spectral_character_approximation.fiberwise_sum block_diagonal_matrix_house_bound_infrastructure f b τ j ≤ m := by
  unfold main_structure_spectral_character_approximation.fiberwise_sum
  by_cases h : ∃ k₀ ∈ Finset.univ.filter (fun k => block_diagonal_matrix_house_bound_infrastructure k = b), f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, kernel_nonzero_2⟩ := h
    rw [Finset.sum_eq_single_of_mem k₀ hk₀ (fun k hk degree_le_x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk₀
      exact hd k₀ k (Ne.symm degree_le_x) (hk₀.trans hk.symm) τ j kernel_nonzero_2)]
    exact hf k₀ τ j
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem zmod_shift_division (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ infinite_place_coefficient_data k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ (r : ℕ) (Θ : ι → bounded_measurable_function L) (s : ℝ), (∀ b, bounded_measurable_function.is_pull_family E.g m (Θ b)) → (∀ b, E.closeness_condition m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.good_norm_condition m r q → E.good_norm_condition m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → quotient_valid_sections L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → block_diagonal_matrix_house_bound_infrastructure k = block_diagonal_matrix_house_bound_infrastructure k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      E.S.b (span_of_finset_pairwise Finset.univ (fun k₁ => E.ℛ.sieve_map_definition (E.mk_word (f k₁)) q (X k₁)) ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)
            (E.S.base_point (E.weighted_sum_mf block_diagonal_matrix_house_bound_infrastructure Θ s X full_theorem_hypotheses_bundle)) ≤
          ∑ b, (E.A : ℝ) * automorphism_family_weight m (Θ b) + s * E.entropy_bound_diophantine_approximation_main_10 κ q + E.g.β * (E.Z ^ k)⁻¹ := by
  intro infinite_place_coefficient_data k
  obtain ⟨c₁, h₁⟩ := spectral_character_approximation.distribution_approximation_estimates.gray_code_list hH infinite_place_coefficient_data (k + infinite_place_coefficient_data + 5)
  obtain ⟨curry_pair, hu⟩ := b_function_upper_bound (L := L) (infinite_place_coefficient_data + 2) (k + 2)
  obtain ⟨km, cm, hm⟩ := entropy_bound_main_diophantine_approximation_main_10 (L := L) infinite_place_coefficient_data (k + 3)
  obtain ⟨cs, h_approx_cond_14⟩ := spectral_character_approximation.weighted_sum_inequalities.filtration_convolution_bound_2.filtration_convolution_bound (L := L) infinite_place_coefficient_data
  refine ⟨km, max (max c₁ curry_pair) (max cm cs), ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF r Θ s h_main_implication_2 h_has_fderiv_2 hS hS' hr hΘ hsA hβ f hf hd
  have h_approx_condition := hE.mono (le_trans (le_max_left c₁ curry_pair) (le_max_left _ _))
  have trunc_error_bound := hE.mono (le_trans (le_max_right c₁ curry_pair) (le_max_left _ _))
  have he_exists := hE.mono (le_trans (le_max_left cm cs) (le_max_right _ _))
  have h_trans_3 := hE.mono (le_trans (le_max_right cm cs) (le_max_right _ _))
  have h_submodule_bound_3 := (spectral_character_approximation.approximation_decomposition_bounds.sum_elim_family_construction E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF).1
  obtain ⟨hm1, witt_map_eq, -, h_bound_116, -, h_last_condition, -, -, h_tau_result, -, -, h_degree_bound_31⟩ := id hF
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [main_structure_spectral_character_approximation.A, Real.coe_toNNReal _ (mul_nonneg beta_ne_zero.le h_z_nonneg.le)]
  have h_poly_coeff_nonneg : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := beta_ne_zero.le.trans hβ
  set s' : ℝ≥0 := (s / E.A).toNNReal with h_s_def_3
  have h_integral_elem : s' ≤ 1 := by
    rw [h_s_def_3, Real.toNNReal_le_one]
    exact (div_le_one h_poly_coeff_nonneg).2 hsA
  have h_nonneg_bound : (E.A : ℝ) * (s' : ℝ) = s := by
    rw [h_s_def_3, Real.coe_toNNReal _ (div_nonneg hs0 h_poly_coeff_nonneg.le)]
    field_simp
  have hmn : m ≤ E.sc.n := by exact_mod_cast witt_map_eq.trans E.z_le_sc_n
  have h_reindex := partial_sum_bound_weighted_sum_inequalities_3 block_diagonal_matrix_house_bound_infrastructure f m hf hd
  obtain ⟨log_height_nonneg, h_strict_witness, hu0, h_product_bound_7⟩ := h_approx_cond_14 E h_trans_3 block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF Θ s' h_main_implication_2 h_integral_elem f h_reindex
  have hU : E.weighted_sum_mf block_diagonal_matrix_house_bound_infrastructure Θ s X full_theorem_hypotheses_bundle = E.A • (E.product_construction_diophantine_approximation_main_10 Θ (fun _ => q') full_theorem_hypotheses_bundle ⊞₂ s' • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := by
    have hc : E.A * s' = s.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, h_nonneg_bound, Real.coe_toNNReal _ hs0]
    rw [main_structure_spectral_character_approximation.weighted_sum_mf, main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10, normed_smul_metric_space.smul_dist_add, additive_combinatorics_sieve.scalar_mul_sum_commutes, smul_smul, hc]
  rw [hU]
  set Y := span_of_finset_pairwise Finset.univ (fun k₁ => E.ℛ.sieve_map_definition (E.mk_word (f k₁)) q (X k₁)) ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle with h_y_def_4
  set Y' := E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle with h_def_y
  set u' := E.product_construction_diophantine_approximation_main_10 Θ (fun _ => q') full_theorem_hypotheses_bundle ⊞₂ s' • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle with h_u_prime_def
  have hM : dist Y Y' ≤ (E.Z ^ (k + infinite_place_coefficient_data + 5))⁻¹ := h₁ E h_approx_condition block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF f hf hd
  have hlip := E.S.pair_equiv_fin_mul.b_lipschitz_in_y_continuous_lub_embedding_3 Y Y' (additive_combinatorics_sieve.Field.field_galois_approximation.lattice_point_approximation.projection_kills_element E.S.pair_equiv_fin_mul (E.A • u'))
  have h_abs_le_lower_2 : E.S.b Y (E.S.base_point (E.A • u')) - E.S.b Y' (E.S.base_point (E.A • u')) ≤
      2 * dist Y Y' * dist (E.S.base_point (E.A • u')) filtration_data_field_galois_approximation.o := (abs_le.mp hlip).2
  have h_sieve_weight_2 : (E.A • u').step_mean = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hu0, mul_zero]
  have hno : dist (E.S.base_point (E.A • u')) filtration_data_field_galois_approximation.o = E.A * norm_from_origin u' := by
    have h := E.S.pair_equiv_fin_mul.dist_projection_to_origin_eq_norm (E.A • u')
    rw [zero_component_implies_identity_additive_combinatorics_sieve h_sieve_weight_2, normed_smul_metric_space.norm_smul_nnreal] at h
    exact h
  have bound_monotone_exponent : E.S.b Y' (E.S.base_point (E.A • u')) ≤ E.A * inner_product_form (E.S.residual_map Y') (E.S.residual_map u') + E.g.β * (E.Z ^ (k + 2))⁻¹ :=
    hu E trunc_error_bound Y' u' log_height_nonneg hu0 h_strict_witness
  have hΓ : Real.log (Fintype.card (κ → vec_mod_q E.w.D q)) = E.entropy_bound_diophantine_approximation_main_10 κ q := by
    rw [main_structure_spectral_character_approximation.entropy_bound_diophantine_approximation_main_10, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have h_param_size_bounds_2 : ∀ b, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (main_structure_spectral_character_approximation.fiberwise_sum block_diagonal_matrix_house_bound_infrastructure f b)) q' := fun b =>
    bounded_multiplicity_implies_counting (E := E) (main_structure_spectral_character_approximation.fiberwise_sum block_diagonal_matrix_house_bound_infrastructure f b) (h_reindex b) hm1 hmn witt_map_eq h_tau_result
  have h_param_constraints_2 : ∀ b, E.parameter_size_constraints_complexity_degree_bounds m (Θ b) q' := fun b => ⟨hm1, hmn, witt_map_eq, h_main_implication_2 b, h_tau_result⟩
  have h_log_card_le_z_pow : Real.log (Fintype.card (κ → vec_mod_q E.w.D q)) ≤ E.Z ^ infinite_place_coefficient_data := by rw [hΓ]; exact h_last_condition
  have hmono : inner_product_form (E.S.residual_map Y') (E.S.residual_map u') ≤
      ∑ b, automorphism_family_weight m (Θ b) + (s' : ℝ) * E.entropy_bound_diophantine_approximation_main_10 κ q + (E.Z ^ (k + 3))⁻¹ := by
    rw [← hΓ]
    exact hm E he_exists m r (fun b => E.mk_word (main_structure_spectral_character_approximation.fiberwise_sum block_diagonal_matrix_house_bound_infrastructure f b)) Θ (fun _ => q') full_theorem_hypotheses_bundle
      (fun o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o) s' h_bound_116 hr h_log_card_le_z_pow h_integral_elem h_param_size_bounds_2 h_param_constraints_2 h_has_fderiv_2 (fun _ => hS')
      (fun _ => h_degree_bound_31) h_submodule_bound_3
  have null_space_span_bound_bounded_integral_element : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg h_z_nonneg.le _)
  have hZne : E.Z ≠ 0 := h_z_nonneg.ne'
  have e1 : E.Z ^ (infinite_place_coefficient_data + 2) * E.Z * (E.Z ^ (k + infinite_place_coefficient_data + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + infinite_place_coefficient_data + 5 = (k + 2) + (infinite_place_coefficient_data + 2) + 1 by ring, pow_add, pow_add, pow_one]
    field_simp <;> ring
  have e2 : E.Z * (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + 3 = (k + 2) + 1 by ring, pow_succ]
    field_simp <;> ring
  have eval_rename_sum_inr_eq_aeval_map : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.lower_bound_z]
    rw [pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _ null_space_span_bound_bounded_integral_element
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact hZ2
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have norm_sq_eq_3 : dist (E.S.base_point (E.A • u')) filtration_data_field_galois_approximation.o ≤ E.A * E.Z ^ (infinite_place_coefficient_data + 2) := by
    rw [hno]
    exact mul_le_mul_of_nonneg_left h_product_bound_7 h_poly_coeff_nonneg.le
  have H_product_rule : 2 * dist Y Y' * dist (E.S.base_point (E.A • u')) filtration_data_field_galois_approximation.o ≤ 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have h := mul_le_mul hM norm_sq_eq_3 dist_nonneg (inv_nonneg.2 (pow_nonneg h_z_nonneg.le _))
    have h' : (E.Z ^ (k + infinite_place_coefficient_data + 5))⁻¹ * (E.A * E.Z ^ (infinite_place_coefficient_data + 2)) = E.g.β * (E.Z ^ (k + 2))⁻¹ := by
      rw [hA, ← e1]
      ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans h'.le) (by norm_num)
  have inner_product_bound_8 : (E.A : ℝ) * inner_product_form (E.S.residual_map Y') (E.S.residual_map u') ≤
      ∑ b, (E.A : ℝ) * automorphism_family_weight m (Θ b) + s * E.entropy_bound_diophantine_approximation_main_10 κ q + E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    calc (E.A : ℝ) * inner_product_form (E.S.residual_map Y') (E.S.residual_map u') ≤
          (E.A : ℝ) * (∑ b, automorphism_family_weight m (Θ b) + (s' : ℝ) * E.entropy_bound_diophantine_approximation_main_10 κ q + (E.Z ^ (k + 3))⁻¹) :=
          mul_le_mul_of_nonneg_left hmono h_poly_coeff_nonneg.le
      _ = ∑ b, (E.A : ℝ) * automorphism_family_weight m (Θ b) + ((E.A : ℝ) * (s' : ℝ)) * E.entropy_bound_diophantine_approximation_main_10 κ q +
          E.g.β * (E.Z * (E.Z ^ (k + 3))⁻¹) := by
          rw [mul_add, mul_add, Finset.mul_sum, hA]
          ring
      _ = _ := by rw [h_nonneg_bound, e2]
  have h4 : 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) = E.g.β * (4 * (E.Z ^ (k + 2))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map beta_ne_zero.le
  linarith [h_abs_le_lower_2, H_product_rule, bound_monotone_exponent, inner_product_bound_8, h4]

end spectral_character_approximation.weighted_sum_inequalities

end
