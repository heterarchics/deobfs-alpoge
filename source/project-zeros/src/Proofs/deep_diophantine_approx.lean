module

public import Proofs.sieve_weighted_bounds
public import Proofs.large_param_existence_2
public import Proofs.flat_function_bounds
public import Proofs.support_bound_threshold
public import Proofs.sieve_error_bound_3
public import Proofs.index_restriction_decomposition

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.diophantine_approximation_threshold

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem box_expand (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p ∈ R.special_primes_attached, ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle → ∀ bi : Fin tendsto_to_zero_transverse_tendsto.I × Fin R.chain_module_at_index,
      haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2;
      -(tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / (2 * (Fintype.card R.irreducible_complex_representation_data : ℝ))) ≤
        (R.dense_embedding p.1).b (R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi)))) tendsto_to_zero_transverse_tendsto.q (X (.inr bi)))
          ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_disjoint_surjective_2, h_extra_hypothesis_4⟩ := section_distance_inequality_bounds.param_matrix (L := L) β₀ A a K₀ Q cH
  obtain ⟨supported_by_K_only, hL⟩ := main_structure_spectral_character_approximation.sieve_approximation_error_bound hH 3 3
  refine ⟨max (max cF h_disjoint_surjective_2) supported_by_K_only, fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨j_invariant_formula_sigma_embedding_derivations, monomial_basis_function⟩ := hF threshold_n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨h_tuple_exists, h_second_comp⟩ := h_extra_hypothesis_4 threshold_n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max j_invariant_formula_sigma_embedding_derivations h_tuple_exists) 1, fun tendsto_to_zero_transverse_tendsto R hx p hp X full_theorem_hypotheses_bundle h_encard_le bi => ?_⟩
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  have hx0 : max j_invariant_formula_sigma_embedding_derivations h_tuple_exists ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) hx
  obtain ⟨h_intro_23, h_intro_var_14, -, -, -, -, -, h_monomial_basis, -, -, -, -⟩ := monomial_basis_function tendsto_to_zero_transverse_tendsto R (le_trans (le_max_left _ _) hx0)
  obtain ⟨h_main_4, -, -, -, -, -, w_card_bound, -⟩ := h_second_comp tendsto_to_zero_transverse_tendsto R (le_trans (le_max_right _ _) hx0) p
  have h_extra_hypothesis_4 := h_main_4 X full_theorem_hypotheses_bundle h_encard_le
  set E : main_structure_spectral_character_approximation L := R.L' p with hE
  have intro_hypothesis : E.valid_encoding_structure_conditional_midpoint_protocol threshold_n := R.valid_encoding_conditional p.1 p.2
  have hP : E.P = Q := (Finset.mem_filter.mp hp).2
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast R.prime_q.one_lt.le
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) R.lower_bound_z
  have hh : 0 ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (pow_nonneg (by linarith [R.lower_bound_z]) _) R.sieve_height_bound
  have ha₀ : 0 ≤ tendsto_to_zero_transverse_tendsto.a₀ := by unfold sieve_data_spectral_character_approximation.a₀; exact mul_nonneg hh (by linarith)
  have analytic_sum_eq : ∀ (b : Fin tendsto_to_zero_transverse_tendsto.I) τ u, ∑ i ∈ Finset.range (E.alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b},
      R.S k.1 (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log E.P) ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2 := by
    intro b τ u
    have := h_intro_var_14 p b τ u
    simpa only [flat_function_bounds.finsum_filter_eq_subtype R.index_to_component b] using this
  have q_minus_n_nonneg : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 := by positivity
  have h_deriv_ne : ∀ τ j, E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi)) τ j ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := fun τ j => by
    have h1 : (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 :=
      flat_function_bounds.flat_bound_by_uniform_M (h_intro_23 p (R.index_to_component (.inr bi))) q_minus_n_nonneg (analytic_sum_eq (R.index_to_component (.inr bi))) ⟨.inr bi, rfl⟩ τ j
    have h2 : (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by
      linarith [show (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling from Nat.cast_nonneg _]
    exact_mod_cast h2
  obtain ⟨hm1, witt_map_eq, -, -, -, -, -, h_sieve_bound_4, -⟩ := id h_extra_hypothesis_4
  have unit_factorization_2 : E.parameter_size_constraints_complexity_degree_bounds tendsto_to_zero_transverse_tendsto.log_sq_ceiling (E.mk_word (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi)))) tendsto_to_zero_transverse_tendsto.q :=
    ⟨hm1, by exact_mod_cast le_trans witt_map_eq R.z_le_sc_n, witt_map_eq, main_structure_spectral_character_approximation.approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E h_deriv_ne, h_sieve_bound_4⟩
  have h_q0_ge_two : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.two_le
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have q0_bound_ineq : 2 * (R.q₀ : ℝ) ^ 3 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ E.Z := by
    have h1 : 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
      calc 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) * (R.q₀ : ℝ) ^ 3 := by gcongr
        _ = (R.q₀ : ℝ) ^ (3 + 1) := by ring
        _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.a_nonneg])
    have h3 := R.z_upper_bound
    calc 2 * (R.q₀ : ℝ) ^ 3 * tendsto_to_zero_transverse_tendsto.x ^ 2
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by
          gcongr
      _ ≤ E.Z := h3
  have hβ : E.g.β = tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x / (R.q₀ : ℝ) ^ 3 := by rw [← R.β_eq]; exact R.beta_preserved p.1 p.2
  have h_scaled_x_sq_nonneg : 0 ≤ tendsto_to_zero_transverse_tendsto.scaled_x_squared := by unfold sieve_data_spectral_character_approximation.scaled_x_squared; positivity
  have scaled_x_sq_bound : tendsto_to_zero_transverse_tendsto.scaled_x_squared ≤ (E.A : ℝ) := by
    unfold main_structure_spectral_character_approximation.A
    rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]
    unfold sieve_data_spectral_character_approximation.scaled_x_squared sieve_data_spectral_character_approximation.a₀
    rw [hβ]
    have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hq3]
    have := mul_le_mul_of_nonneg_left q0_bound_ineq (mul_nonneg hh (by linarith : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x))
    nlinarith [this]
  have hdvd : E.P ^ R.r' ∣ R.q' := by
    rw [hP]; unfold full_sieve_construction.q'; exact Dvd.intro _ rfl
  have h_lin_indep_3 : (R.r' : ℝ) ≤ E.Z ^ 3 := by
    have hS := (h_monomial_basis p hp).2.1
    rw [hP] at hS
    have lo_sq_bound : 1 ≤ E.Υ ^ 4 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
    have hQq : (Q : ℝ) ^ R.r' ≤ tendsto_to_zero_transverse_tendsto.q := by
      have : Q ^ R.r' ≤ tendsto_to_zero_transverse_tendsto.q := le_trans (Nat.le_mul_of_pos_right _ lo_sq_bound) hS
      exact_mod_cast this
    have h_log_eq : 1 ≤ Real.log Q := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      have : (5 : ℝ) ≤ Q := by exact_mod_cast R.q_lower_bound_2
      linarith
    have hr : (R.r' : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 := by
      have h1 : (R.r' : ℝ) * Real.log Q ≤ Real.log tendsto_to_zero_transverse_tendsto.q := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hQq
      have h2 := tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds
      nlinarith [Nat.cast_nonneg (α := ℝ) R.r']
    have h4 : 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ E.Z := by
      have h := one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ R.q₀)
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg tendsto_to_zero_transverse_tendsto.x)]
    calc (R.r' : ℝ) ≤ E.Z := le_trans hr h4
      _ ≤ E.Z ^ 3 := le_self_pow₀ jac_det_field (by norm_num)
  have h_l_exists_2 := (hL E (intro_hypothesis.mono (le_trans (le_max_right _ _) hc)) R.index_to_component tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q R.q' X full_theorem_hypotheses_bundle (h_main_4 X full_theorem_hypotheses_bundle h_encard_le)
    R.r' tendsto_to_zero_transverse_tendsto.scaled_x_squared h_scaled_x_sq_nonneg scaled_x_sq_bound hdvd h_lin_indep_3 (E.mk_word (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi)))) (.inr bi) unit_factorization_2).2
  have zmod_two_2 : E.combined_mf_with_pair R.index_to_component (E.P ^ R.r') X full_theorem_hypotheses_bundle = R.zmod_two X full_theorem_hypotheses_bundle := by rw [hP]; rfl
  rw [zmod_two_2] at h_l_exists_2
  have kernel_nonzero_2 : (0 : ℝ) < (Fintype.card R.irreducible_complex_representation_data : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨.inr bi⟩)
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have h_matrix_patch_eq : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ E.Z := (id h_extra_hypothesis_4).2.1
  have h_frac_simplify : tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 ≤ E.Z * tendsto_to_zero_transverse_tendsto.a₀ := by
    unfold sieve_data_spectral_character_approximation.prime_scaled_bound
    have hPQ : ((p.1.1.P : ℕ) : ℝ) = Q := by exact_mod_cast hP
    rw [hPQ, div_le_iff₀ (by linarith)]
    calc (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * tendsto_to_zero_transverse_tendsto.a₀ ≤ E.Z * tendsto_to_zero_transverse_tendsto.a₀ := mul_le_mul_of_nonneg_right h_matrix_patch_eq ha₀
      _ ≤ E.Z * tendsto_to_zero_transverse_tendsto.a₀ * Q := le_mul_of_one_le_right (mul_nonneg h_z_nonneg.le ha₀) h_q_plus_one_bound
  have h_x_le_pow8 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by exact_mod_cast R.I_pos
  have h_sum_bound_3 : E.g.β * (E.Z ^ 3)⁻¹ ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / (2 * (Fintype.card R.irreducible_complex_representation_data : ℝ)) := by
    have ceiling_quotient_formula : E.g.β * (E.Z ^ 2)⁻¹ ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / 2 / (Fintype.card R.irreducible_complex_representation_data : ℝ) := by
      rw [le_div_iff₀ kernel_nonzero_2]; linarith [w_card_bound]
    have degree_formula_local_embedding_approximation : E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := by ring
    have pair_four_eq_neg_2 : tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 / E.Z ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ := by
      rw [div_le_iff₀ h_z_nonneg]
      nlinarith [le_mul_of_one_le_left ha₀ hI, mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha₀ hI) h_z_nonneg.le]
    have pair_five_eq_inv : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / (2 * (Fintype.card R.irreducible_complex_representation_data : ℝ)) := by positivity
    calc E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := degree_formula_local_embedding_approximation
      _ ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / 2 / (Fintype.card R.irreducible_complex_representation_data : ℝ) / E.Z := div_le_div_of_nonneg_right ceiling_quotient_formula h_z_nonneg.le
      _ = tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 / E.Z * (tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / (2 * (Fintype.card R.irreducible_complex_representation_data : ℝ))) := by ring
      _ ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * (tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / (2 * (Fintype.card R.irreducible_complex_representation_data : ℝ))) := mul_le_mul_of_nonneg_right pair_four_eq_neg_2 pair_five_eq_inv
      _ = tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / (2 * (Fintype.card R.irreducible_complex_representation_data : ℝ)) := by ring
  have hR : E.S = R.dense_embedding p.1 := rfl
  have hℛ : E.ℛ = R.ℛ := rfl
  rw [hR, hℛ] at h_l_exists_2
  exact le_trans (neg_le_neg h_sum_bound_3) h_l_exists_2

end spectral_character_approximation.diophantine_approximation_threshold

end
