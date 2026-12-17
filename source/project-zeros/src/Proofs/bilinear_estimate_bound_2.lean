module

public import Proofs.sieve_weighted_bounds
public import Proofs.galois_field_decomposition
public import Proofs.threshold_existence_inequality
public import Proofs.joint_error_bounds
public import Proofs.b_lipschitz_subadditivity

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.bilinear_form_lower_bound.bilinear_estimate_dD_bound

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dD_bound_IX {I s x d D : ℝ} (hI : 0 ≤ I) (hx : 1 ≤ x) (moller_character_formula : 0 ≤ d) (hD0 : 0 ≤ D)
    (hd : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hD : D ≤ s * Real.sqrt I * x ^ 2) :
    d * D ≤ I * s * x ^ (-8 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hsq : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI
  have eval_sum_result : (x ^ (-10 : ℝ)) ^ 2 = x ^ (-20 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have linear_bound_sq : x ^ (-25 : ℝ) ≤ x ^ (-20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he : 0 ≤ Real.sqrt I * x ^ (-10 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx0.le _)
  have h_moller_cond : d ≤ Real.sqrt I * x ^ (-10 : ℝ) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-10 : ℝ)) ^ 2 := by
      rw [mul_pow, hsq, eval_sum_result]; exact hd.trans (mul_le_mul_of_nonneg_left linear_bound_sq hI)
    nlinarith
  have z_sub_x_ne_zero : x ^ (-10 : ℝ) * x ^ 2 = x ^ (-8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  calc d * D ≤ (Real.sqrt I * x ^ (-10 : ℝ)) * (s * Real.sqrt I * x ^ 2) := mul_le_mul h_moller_cond hD hD0 he
    _ = Real.sqrt I ^ 2 * s * (x ^ (-10 : ℝ) * x ^ 2) := by ring
    _ = I * s * x ^ (-8 : ℝ) := by rw [hsq, z_sub_x_ne_zero]

theorem currying_linear_equiv (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ v : R.supp → Fin tendsto_to_zero_transverse_tendsto.I → main_structure_spectral_character_approximation.weight_function_type L, (∀ p b, (R.L' p).good_vector_condition_spectral_character_approximation tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) (v p b)) →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      ∀ p ∈ R.min_as_double_indicator_sum,
        (R.dense_embedding p.1).b (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) ≤
          (R.dense_embedding p.1).b
              ((haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
                span_of_finset_pairwise Finset.univ fun k => R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k)) ⊞₂
                R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle)
              ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) +
            tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := spectral_character_approximation.threshold_existence_2.existence_of_threshold_c (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := spectral_character_approximation.asymptotic_error_bounds.first_error_bound (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ threshold_n (le_of_max_le_left h_cubic_bound_9) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, hx₂⟩ := hc₂ threshold_n (le_of_max_le_right h_cubic_bound_9) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max 1 (max x₁ x₂), fun tendsto_to_zero_transverse_tendsto R hx v boolean_component_weight X full_theorem_hypotheses_bundle h_encard_le p hp => ?_⟩
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := (le_max_left _ _).trans hx
  have hd := hx₁ tendsto_to_zero_transverse_tendsto R ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) p X full_theorem_hypotheses_bundle h_encard_le
  have hN := hx₂ tendsto_to_zero_transverse_tendsto R ((le_max_right _ _).trans ((le_max_right _ _).trans hx)) p hp (v p) (fun b => boolean_component_weight p b)
    X full_theorem_hypotheses_bundle h_encard_le
  have top_val_eq : entropy_decomposition_determinant.top_val (tendsto_to_zero_transverse_tendsto.w.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact tendsto_to_zero_transverse_tendsto.w.W.mass
  have hvol := ((R.dense_embedding p.1).pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)).2.1
  have hdn : dist ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) filtration_data_field_galois_approximation.o ≤ norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) := by
    have h0 := (R.dense_embedding p.1).pair_equiv_fin_mul.dist_projection_to_origin_eq_norm (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)
    have h2 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp top_val_eq (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)
    have h3 := norm_nonneg_normed_cone_structure_3 (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle).is_rat_of
    have h4 := norm_nonneg_normed_cone_structure_3 (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)
    have h5 : norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle).is_rat_of ≤ norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) := by
      nlinarith [sq_nonneg (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle).step_mean]
    exact h0.le.trans h5
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have hl := spectral_character_approximation.b_lipschitz_subadditivity.b_lipschitz (R.dense_embedding p.1) (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle)
    ((span_of_finset_pairwise Finset.univ fun k => R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k)) ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle)
    hvol
  have height_product_bound_height_invariance_and_dependence : dist (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle)
      ((span_of_finset_pairwise Finset.univ fun k => R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k)) ⊞₂
        R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ≤
      dist (R.construct_height_function X) (span_of_finset_pairwise Finset.univ fun k => R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k)) := by
    simpa using op_lipschitz (R.construct_height_function X) (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle)
      (span_of_finset_pairwise Finset.univ fun k => R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k)) (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle)
  have hI : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := Nat.cast_nonneg _
  have key := dD_bound_IX hI hx1 dist_nonneg dist_nonneg hd (hdn.trans hN)
  have hm := mul_le_mul_of_nonneg_right height_product_bound_height_invariance_and_dependence (dist_nonneg (x := (R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle))
    (y := filtration_data_field_galois_approximation.o))
  rw [abs_le] at hl
  linarith [hl.2, hm, key]

end spectral_character_approximation.bilinear_form_lower_bound.bilinear_estimate_dD_bound

end
