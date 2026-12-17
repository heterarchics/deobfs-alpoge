module

public import Proofs.sieve_weighted_bounds
public import Proofs.large_param_existence_2
public import Proofs.flat_indicator_diophantine
public import Proofs.support_bound_threshold
public import Proofs.energy_bound_existence_thresholds
public import Proofs.diophantine_approximation_bound_4
public import Proofs.sieve_error_bound_3
public import Proofs.index_restriction_decomposition
public import Proofs.independence_sieve_construction
public import Proofs.flat_function_degree_bound
public import Proofs.diophantine_approx_bound_2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.diophantine_approximation_threshold

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_threshold_x0_diophantine_approximation_threshold (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p ∈ R.special_primes_attached, ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle → ∀ ν : Fin tendsto_to_zero_transverse_tendsto.N,
      haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
      ∑ τ, ∑ j ∈ Finset.range (R.L' p).alg_closure_zmod_p_unitary_approximation_setup, (R.L' p).eta_times_n1_minus_one * (R.L' p).exponential_threshold_diophantine_approximation_main_10 j *
          ((R.r' : ℝ) * ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) - tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / (4 * (Fintype.card R.irreducible_complex_representation_data : ℝ)) ≤
        (R.dense_embedding p.1).b (R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)))) tendsto_to_zero_transverse_tendsto.q (X (.inl ν)))
          ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, affine_theta_formula⟩ := main_structure_spectral_character_approximation.main_lower_bound_diophantine_approximation_main_10 hH 2
  obtain ⟨cG, canonical_in_open⟩ := main_structure_spectral_character_approximation.sieve_approximation_error_bound hH 3 2
  obtain ⟨combined_param, hA⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  obtain ⟨tower_height_base, hB⟩ := section_distance_inequality_bounds.param_matrix (L := L) β₀ A a K₀ Q cH
  obtain ⟨mod_Mprime_lift, hC⟩ := section_distance_inequality_bounds.average_gap hH 2 β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := diophantine_approximation_bound.trivial_map_with_valuation (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max cF cG) (max combined_param tower_height_base)) (max mod_Mprime_lift cS), fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  have hcF : cF ≤ threshold_n := le_trans (by simp) hc
  have power_series_homogenized_eval : cG ≤ threshold_n := le_trans (by simp) hc
  obtain ⟨x₁, g₁⟩ := hA threshold_n (le_trans (by simp) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, g₂⟩ := hB threshold_n (le_trans (by simp) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₃, g₃⟩ := hC threshold_n (le_trans (by simp) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₄, g₄⟩ := hS threshold_n (le_trans (by simp) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max x₁ x₂) (max x₃ x₄), fun tendsto_to_zero_transverse_tendsto R hx p hp X full_theorem_hypotheses_bundle h_encard_le ν => ?_⟩
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  obtain ⟨h_intro_23, -, -, -, -, -, closure_prop, h_closure_result, -, -, -, -⟩ := g₁ tendsto_to_zero_transverse_tendsto R (le_trans (by simp) hx)
  obtain ⟨h_extra_hypothesis_4, -, -, -, -, -, -, -⟩ := g₂ tendsto_to_zero_transverse_tendsto R (le_trans (by simp) hx) p
  obtain ⟨unit_factorization_2, -⟩ := g₃ tendsto_to_zero_transverse_tendsto R (le_trans (by simp) hx) p
  obtain ⟨hnr, h_lin_indep_3, h_squared_norm_mul, h_sieve_bound_4, h_scaled_x_sq_nonneg, h_good_limit_3, hra, h_sum_bound_3⟩ := g₄ tendsto_to_zero_transverse_tendsto R (le_trans (by simp) hx)
  have h_conjugation : (R.L' p).P = Q := (Finset.mem_filter.1 hp).2
  have encoding_valid_2 : (R.L' p).valid_encoding_structure_conditional_midpoint_protocol cF := main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono hcF (R.valid_encoding_conditional p.1 p.2)
  have h_valid_encoding_6 : (R.L' p).valid_encoding_structure_conditional_midpoint_protocol cG := main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono power_series_homogenized_eval (R.valid_encoding_conditional p.1 p.2)
  have hβ : (R.L' p).g.β = R.β := R.beta_preserved p.1 p.2
  have jac_det_field : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.lower_bound_z
  have h_deriv_ne : ∀ τ j, (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) τ j ≤ tendsto_to_zero_transverse_tendsto.sc.n := fun τ j =>
    main_structure_spectral_character_approximation.flat_bounded_by_n (h_intro_23 p (R.index_to_component (.inl ν))) ⟨.inl ν, rfl⟩ τ j
  have bound_second : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < (R.L' p).alg_closure_zmod_p_unitary_approximation_setup → y.2 < (R.L' p).alg_closure_zmod_p_unitary_approximation_setup →
      (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) x.1 x.2 ≠ 0 → (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) y.1 y.2 ≠ 0 →
      (R.L' p).galois_action_shift x = (R.L' p).galois_action_shift y → x = y := fun x y _ _ hx hy ht =>
    main_structure_spectral_character_approximation.flat_injectivity (h_intro_23 p (R.index_to_component (.inl ν))) ⟨.inl ν, rfl⟩ hx hy ht
  have ideal_restriction_norm_bound : ∀ τ j, j < (R.L' p).alg_closure_zmod_p_unitary_approximation_setup → (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) τ j ≠ 0 →
      (R.r' : ℝ) * (R.L' p).exponential_threshold_diophantine_approximation_main_10 j ≤ tendsto_to_zero_transverse_tendsto.scaled_x_squared := fun τ j _ hf =>
    (mul_le_mul_of_nonneg_left
      (flat_function_degree.flat_function_degree_bound R p (h_intro_23 p (R.index_to_component (.inl ν))) ⟨.inl ν, rfl⟩ τ j hf)
      (Nat.cast_nonneg _)).trans hra
  have scaled_x_sq_le_beta_z : tendsto_to_zero_transverse_tendsto.scaled_x_squared ≤ (R.L' p).g.β * (R.L' p).Z := by rw [hβ]; exact h_good_limit_3
  have hnn : tendsto_to_zero_transverse_tendsto.sc.n ≤ (R.L' p).sc.n := by
    show tendsto_to_zero_transverse_tendsto.sc.n ≤ R.sc'.n
    rw [R.n'_eq]; exact_mod_cast h_squared_norm_mul.trans (Nat.le_ceil _)
  have h_degree_bound_36 : (R.L' p).parameter_size_constraints_complexity_degree_bounds tendsto_to_zero_transverse_tendsto.sc.n ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)))) tendsto_to_zero_transverse_tendsto.q :=
    ⟨tendsto_to_zero_transverse_tendsto.sc.n_at_least_one, hnn, h_squared_norm_mul, main_structure_spectral_character_approximation.approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds (R.L' p) h_deriv_ne, h_sieve_bound_4⟩
  have h_upsilon_sq_bound : (tendsto_to_zero_transverse_tendsto.q : ℝ) * (R.L' p).Υ ≤ Real.exp ((R.L' p).Z ^ 2) := (closure_prop p).2.2.2
  have hX : uniform_random_variable (X (.inl ν)) := R.X_k_satisfies_independence_sieve_construction h_encard_le _
  have hF := affine_theta_formula (R.L' p) encoding_valid_2 tendsto_to_zero_transverse_tendsto.sc.n R.r' tendsto_to_zero_transverse_tendsto.q ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν))) tendsto_to_zero_transverse_tendsto.scaled_x_squared (X (.inl ν))
    tendsto_to_zero_transverse_tendsto.sc.n_at_least_one hnr h_lin_indep_3 h_deriv_ne bound_second ideal_restriction_norm_bound scaled_x_sq_le_beta_z h_degree_bound_36 (h_closure_result p hp) h_upsilon_sq_bound hX
  have htA : tendsto_to_zero_transverse_tendsto.scaled_x_squared ≤ ((R.L' p).A : ℝ) := scaled_x_sq_le_beta_z.trans (Real.le_coe_toNNReal _)
  have hdvd : (R.L' p).P ^ R.r' ∣ R.q' := by rw [h_conjugation]; exact dvd_mul_right _ _
  have h_r_le_cubic : (R.r' : ℝ) ≤ (R.L' p).Z ^ 3 := h_lin_indep_3.trans (le_self_pow₀ jac_det_field (by norm_num))
  have hG := (canonical_in_open (R.L' p) h_valid_encoding_6 R.index_to_component tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q R.q' X full_theorem_hypotheses_bundle (h_extra_hypothesis_4 X full_theorem_hypotheses_bundle h_encard_le) R.r' tendsto_to_zero_transverse_tendsto.scaled_x_squared h_scaled_x_sq_nonneg htA hdvd h_r_le_cubic
    ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)))) (.inl ν) (unit_factorization_2 (.inl ν))).1
  have h_rank_function : (R.L' p).combined_mf_with_pair R.index_to_component ((R.L' p).P ^ R.r') X full_theorem_hypotheses_bundle = R.zmod_two X full_theorem_hypotheses_bundle := by rw [h_conjugation]; rfl
  have key : (R.dense_embedding p.1).b (R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)))) tendsto_to_zero_transverse_tendsto.q (X (.inl ν)))
        ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) =
      (R.L' p).S.b ((R.L' p).ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)))) tendsto_to_zero_transverse_tendsto.q (X (.inl ν)))
        ((R.L' p).S.base_point (tendsto_to_zero_transverse_tendsto.scaled_x_squared.toNNReal • (R.L' p).combined_mf_with_pair R.index_to_component ((R.L' p).P ^ R.r') X full_theorem_hypotheses_bundle)) := by
    rw [h_rank_function]; rfl
  have h_sum_bound_16 : (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ + (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
      tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / (4 * (Fintype.card R.irreducible_complex_representation_data : ℝ)) := by
    rw [hβ]; show R.β * (R.Z ^ 2)⁻¹ + R.β * (R.Z ^ 2)⁻¹ ≤ _; linarith
  rw [key]
  linarith

end spectral_character_approximation.diophantine_approximation_threshold

end
