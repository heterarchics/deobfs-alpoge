module

public import Proofs.combined_shifted_map_entropy
public import Proofs.galois_field_decomposition
public import Proofs.bilinear_form_subadditivity_2
public import Proofs.negligibility_transfer_bounds
public import Proofs.valuation_linear_bound
public import Proofs.inverse_power_difference_bound
public import Proofs.lattice_projection_approximation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.main_structure_spectral_character_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_inequality_bound_diophantine_approximation_main_10_3 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ infinite_place_coefficient_data k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ (r : ℕ) (Θ : ι → bounded_measurable_function L) (s : ℝ), (∀ b, bounded_measurable_function.is_pull_family E.g m (Θ b)) → (∀ b, E.closeness_condition m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.good_norm_condition m r q → E.good_norm_condition m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ (a : bounded_measurable_function L) (k₁ : κ), E.parameter_size_constraints_complexity_degree_bounds m a q →
      E.S.b (E.ℛ.sieve_map_definition a q (X k₁)) (E.S.base_point (E.A • E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁))) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.sieve_map_definition a q (X k₁)) (E.S.base_point (E.weighted_sum_mf block_diagonal_matrix_house_bound_infrastructure Θ s X full_theorem_hypotheses_bundle)) := by
  intro infinite_place_coefficient_data k
  obtain ⟨of_product, cr, hr⟩ := b_function_triangle_inequality (L := L) (infinite_place_coefficient_data + 2) (k + 1)
  obtain ⟨eigenvalue_bracket_orthogonality, co, ho⟩ := spectral_character_approximation.approximation_decomposition_bounds.valuation_difference_bounds.main_inequality_decay hH infinite_place_coefficient_data (of_product + k + 3)
  obtain ⟨cs, hs⟩ := spectral_character_approximation.approximation_decomposition_bounds.valuation_difference_bounds.filtration_convolution_bound (L := L) infinite_place_coefficient_data
  obtain ⟨cm, hm⟩ := spectral_character_approximation.approximation_decomposition_bounds.move (L := L) infinite_place_coefficient_data
  refine ⟨eigenvalue_bracket_orthogonality, max (max cr co) (max cs cm) + infinite_place_coefficient_data + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF r Θ s h_main_implication_2 h_has_fderiv_2 h_bilinear_bound_2 h_extra_hypothesis_6 h_cubic_identity_2 h_frac_simplify hsA h_graded_ring_cond a k₁ h_good_regime
  have hM1 : cr ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : co ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM3 : cs ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_matroid_closure_3 : cm ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hy0, h_y_pow_ne_zero, hu0, h_product_bound_7, hw0, hwn⟩ :=
    hs E (hE.mono (by omega)) block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF Θ s h_main_implication_2 hsA a k₁ h_good_regime
  obtain ⟨h_inner_bound_5, h_inner_product_zero_4⟩ :=
    ho E (hE.mono (by omega)) block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF r Θ s h_main_implication_2 h_has_fderiv_2 h_bilinear_bound_2 h_extra_hypothesis_6 h_cubic_identity_2 hsA h_graded_ring_cond a k₁ h_good_regime
  have alg_hom_result := hm E (hE.mono (by omega)) block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF Θ s h_main_implication_2 h_frac_simplify hsA h_graded_ring_cond k₁
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have hZne : E.Z ≠ 0 := h_z_nonneg.ne'
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos analytic_approx
  have beta_ne_zero : 0 ≤ E.g.β := le_trans (pow_nonneg valuation_subring_integral.le _) E.beta_T_bounds.1.2.2.2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [main_structure_spectral_character_approximation.A, Real.coe_toNNReal _ (mul_nonneg beta_ne_zero h_z_nonneg.le)]
  have h_inner_product_4 : inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁)))
        (E.S.residual_map (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
          (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)) -
      inner_product_form (E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁))
        (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
          (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ≤ (E.Z ^ of_product)⁻¹ :=
    h_inner_bound_5.trans (inv_anti₀ (pow_pos h_z_nonneg _) (pow_le_pow_right₀ jac_det_field (by omega)))
  have ball_bounded_prop := hr E (hE.mono (by omega)) _ _ _ hy0 hu0 hw0 h_y_pow_ne_zero h_product_bound_7 hwn h_inner_product_4
  have hlip := E.S.pair_equiv_fin_mul.b_lipschitz_in_n_continuous_lub_embedding_3 (E.ℛ.sieve_map_definition a q (X k₁))
    (additive_combinatorics_sieve.Field.field_galois_approximation.lattice_point_approximation.projection_kills_element E.S.pair_equiv_fin_mul (E.weighted_sum_mf block_diagonal_matrix_house_bound_infrastructure Θ s X full_theorem_hypotheses_bundle))
    (additive_combinatorics_sieve.Field.field_galois_approximation.lattice_point_approximation.projection_kills_element E.S.pair_equiv_fin_mul (E.A • (E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁) ⊞₂
          (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
            (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle))))
  have hdist := (additive_combinatorics_sieve.Field.field_galois_approximation.lattice_point_approximation.is_lipschitz_continuous_lub_embedding E.S.pair_equiv_fin_mul _ _).trans alg_hom_result
  have hL := mul_le_mul (mul_le_mul_of_nonneg_left h_y_pow_ne_zero (by norm_num : (0 : ℝ) ≤ 2)) hdist dist_nonneg
    (by positivity)
  have h_variance_inequality := mul_le_mul_of_nonneg_left h_inner_product_zero_4 E.A.coe_nonneg
  rw [mul_neg] at h_variance_inequality
  have h_char_eval : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) E.lower_bound_z
  have null_space_span_bound_bounded_integral_element : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg h_z_nonneg.le _)
  have fourier_parity : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    rw [pow_succ, mul_inv]
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (100 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_char_eval null_space_span_bound_bounded_integral_element) beta_ne_zero
      _ = E.g.β * (E.Z ^ k)⁻¹ / 100 := by ring
  have cross_identity_two : E.Z * (E.Z ^ (k + 1 + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [pow_succ E.Z (k + 1), mul_inv, mul_left_comm, mul_inv_cancel₀ hZne, mul_one]
  have implies_euclidean_plane : (E.A : ℝ) * (E.Z ^ (of_product + k + 3))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    calc (E.A : ℝ) * (E.Z ^ (of_product + k + 3))⁻¹ ≤ (E.A : ℝ) * (E.Z ^ (k + 1 + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h_z_nonneg _) (pow_le_pow_right₀ jac_det_field (by omega)))
            E.A.coe_nonneg
      _ = E.g.β * (E.Z * (E.Z ^ (k + 1 + 1))⁻¹) := by rw [hA]; ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [cross_identity_two]
      _ ≤ _ := fourier_parity
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.chain_edge_lengths_positive.le (sq_nonneg _)
  have hZT : E.Z ^ (infinite_place_coefficient_data + 2) * E.Z * E.Z ^ k ≤ E.sc.T := by
    calc E.Z ^ (infinite_place_coefficient_data + 2) * E.Z * E.Z ^ k = E.Z ^ (infinite_place_coefficient_data + k + 3) := by ring
      _ ≤ E.Z ^ (max (max cr co) (max cs cm) + infinite_place_coefficient_data + k + 10) := pow_le_pow_right₀ jac_det_field (by omega)
      _ ≤ E.sc.T := hE.2.1
  have t_plus_s1_ne : (E.sc.T ^ E.nat_matrix_to_real)⁻¹ ≤ (E.sc.T ^ 10)⁻¹ :=
    inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx (by have := hE.1; omega))
  have h_power_identity_2 : E.sc.T ^ 3 * (E.sc.T ^ 10)⁻¹ = (E.sc.T ^ 7)⁻¹ := by
    rw [show E.sc.T ^ 10 = E.sc.T ^ 3 * E.sc.T ^ 7 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ valuation_subring_integral.ne'), one_mul]
  have h_ramification_tower : E.sc.T ^ 3 * E.sc.e ≤ (E.sc.T ^ 7)⁻¹ := by
    rw [← h_power_identity_2]
    exact mul_le_mul_of_nonneg_left (E.beta_T_bounds.1.1.1.trans t_plus_s1_ne) (pow_nonneg valuation_subring_integral.le _)
  have h7 : (E.sc.T ^ 7)⁻¹ ≤ (100 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (le_trans E.sc.sc_T_lower_bound (le_self_pow₀ analytic_approx (by norm_num)))
  have reduction_coordinate_height_dichotomy : 6 * E.Z ^ (infinite_place_coefficient_data + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k ≤ (2 : ℝ)⁻¹ := by
    calc 6 * E.Z ^ (infinite_place_coefficient_data + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k =
          6 * (E.Z ^ (infinite_place_coefficient_data + 2) * E.Z * E.Z ^ k) * (E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ 6 * E.sc.T * (E.sc.e * E.sc.T ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZT (by norm_num)) he0
      _ = 6 * (E.sc.T ^ 3 * E.sc.e) := by ring
      _ ≤ 6 * (100 : ℝ)⁻¹ := by linarith
      _ ≤ (2 : ℝ)⁻¹ := by norm_num
  have hX : 6 * E.Z ^ (infinite_place_coefficient_data + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := by
    calc 6 * E.Z ^ (infinite_place_coefficient_data + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) =
          6 * E.Z ^ (infinite_place_coefficient_data + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k * (E.Z ^ k)⁻¹ :=
          (mul_inv_cancel_right₀ (pow_ne_zero _ hZne) _).symm
      _ ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy null_space_span_bound_bounded_integral_element
  have lie_adj_intertwining : 2 * E.Z ^ (infinite_place_coefficient_data + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    calc 2 * E.Z ^ (infinite_place_coefficient_data + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) =
          E.g.β * (6 * E.Z ^ (infinite_place_coefficient_data + 2) * E.Z * (E.sc.e * E.sc.T ^ 2)) := by rw [hA]; ring
      _ ≤ E.g.β * ((2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹) := mul_le_mul_of_nonneg_left hX beta_ne_zero
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have h_abs_le_lower_2 : E.S.b (E.ℛ.sieve_map_definition a q (X k₁)) (E.S.base_point (E.A • (E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁) ⊞₂
          (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
            (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)))) -
      2 * E.Z ^ (infinite_place_coefficient_data + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      E.S.b (E.ℛ.sieve_map_definition a q (X k₁)) (E.S.base_point (E.weighted_sum_mf block_diagonal_matrix_house_bound_infrastructure Θ s X full_theorem_hypotheses_bundle)) := by
    have h1 := (abs_le.mp hlip).1
    have h2 := hL
    linarith
  have h_scale_bound_7 : E.S.b (E.ℛ.sieve_map_definition a q (X k₁)) (E.S.base_point (E.A • E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁))) -
      (E.A : ℝ) * (E.Z ^ (of_product + k + 3))⁻¹ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
      E.S.b (E.ℛ.sieve_map_definition a q (X k₁)) (E.S.base_point (E.A • (E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁) ⊞₂
          (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
            (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)))) := by
    linarith
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg beta_ne_zero null_space_span_bound_bounded_integral_element
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
