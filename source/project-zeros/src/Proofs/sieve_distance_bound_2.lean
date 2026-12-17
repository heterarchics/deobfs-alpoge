module
public import Proofs.sieve_distance_bound_3
public import Proofs.cone_orthogonality_identities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem dist_bound_and_sum_inequality {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (c : Core W) (D : dense_data_structure c.W') {k : ℕ}
    (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f) {l δ : ℝ} (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (hfl : ∀ μ, (f μ : ℝ) ≤ l) (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ)
    (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (hf2 : ∫ μ, (f μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p ≤ 4 * l ^ 2)
    (h_j_bound_2 : 4 * k * l * √(Real.log p) / p ≤ 1) {e₁ e₂ : product_finite_type → ZMod p} (he : uniform_random_variable (shifted_pair e₁ e₂))
    (z : Fin k → W.M.F) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure W.M k) (hz : E'.z = z)
    (hg : ∀ v, E'.g v = matrix_map_int_to_ring _ !![1, ((v : ℕ) : ℤ); 0, 1])
    (evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ v : Fin k, dist (z v) (c.core_morphism_map (D.filter_set_def f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ δ)
    (Q : ℤ) (h : ℤ → W.M.F) (hQ : dist (h Q) ((E'.h W.mass).support_pair ((Q : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), 1)) ≤ 1)
    (boolean_component_weight : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ))) ((E'.h W.mass).support_pair (((-((v : ℕ) : ℤ) : ℤ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), 1)) ≤ 1) :
    (∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.core_morphism_map (D.filter_set_def (upper_bound_function_additive_combinatorics_sieve k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.filter_set_def (f - upper_bound_function_additive_combinatorics_sieve k f) e₂)) ≤ k * δ + 2) ∧
    ∑ v : Fin k, inner_product_form (z v) (h (-((v : ℕ) : ℤ))) - norm_from_origin (h Q) ^ 2 ≤
      k * (∫ μ in Set.Ico (1 : ℝ) p, (2 * (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) - f μ)) + 20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
  classical
  have hp3 : 3 ≤ p := le_trans hk hkp
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hf' : measurable_bdd_above_on_Ico p (upper_bound_function_additive_combinatorics_sieve k f) := truncation_partition_and_conditional_expectation.conditional_expectation_preserves_integrability k hf
  have hr : measurable_bdd_above_on_Ico p (f - upper_bound_function_additive_combinatorics_sieve k f) := truncation_partition_and_conditional_expectation.residual_preserves_integrability k hf
  have hm : D.m = inverse_measure_on_Ico p := D.dense_system_measure_is_canonical hp3
  have has_deriv_at_smul_single : ∀ v : Fin k, (fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) =
      fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω := by
    intro v
    funext ω
    push_cast
    ring
  have box_extension_bound : ∀ s : ℤ, dist ((E'.h W.mass).support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), 1))
      ((k : ℝ≥0) • c.core_morphism_map (D.filter_set_def (upper_bound_function_additive_combinatorics_sieve k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.filter_set_def (f - upper_bound_function_additive_combinatorics_sieve k f) e₂)) ≤ k * δ + 1 := by
    intro s
    have h1 := distance_bound_additive_combinatorics_sieve_3 c hkp E' hg s fun v => D.filter_set_def f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω
    rw [hz] at h1
    have hsum : ∑ v : Fin k, dist (z v) (c.core_morphism_map (D.filter_set_def f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤
        k * δ := by
      calc _ ≤ ∑ _v : Fin k, δ := Finset.sum_le_sum fun v _ => evaluation_degree_bound_weighted_homogeneity_evaluation_integral v
        _ = k * δ := by simp
    have h_f_le_mu : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ := fun μ hμ => hfμ μ (by linarith [hμ.1])
    have h_f_vanishes : ∀ μ ∈ Set.Ico (1 : ℝ) p, 2 * l < μ → f μ = 0 := by
      intro μ _ hμ
      by_contra kernel_nonzero_2
      linarith [(hsupp μ kernel_nonzero_2).2]
    have h2 := distance_bound_additive_combinatorics_sieve_2 D hk hkp hf h_f_le_mu (show (0 : ℝ) ≤ 2 * l by linarith) h_f_vanishes he s
    have h3 : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p ≤ 1 := by
      have : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p = 4 * k * l * √(Real.log p) / p := by ring
      linarith
    have h4 : dist (c.core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p (symmetry_extension.slope_at_prime k)
          (fun v => D.filter_set_def f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.core_morphism_map (D.filter_set_def (upper_bound_function_additive_combinatorics_sieve k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.filter_set_def (f - upper_bound_function_additive_combinatorics_sieve k f) e₂)) ≤ 1 := by
      rw [← c.nnonneg_smul, c.core_map_is_isometry.dist_eq]
      linarith
    linarith [dist_triangle ((E'.h W.mass).support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), 1)) (c.core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p (symmetry_extension.slope_at_prime k)
          (fun v => D.filter_set_def f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.core_morphism_map (D.filter_set_def (upper_bound_function_additive_combinatorics_sieve k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.filter_set_def (f - upper_bound_function_additive_combinatorics_sieve k f) e₂))]
  have h_approx_bound_11 : ∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.core_morphism_map (D.filter_set_def (upper_bound_function_additive_combinatorics_sieve k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.filter_set_def (f - upper_bound_function_additive_combinatorics_sieve k f) e₂)) ≤ k * δ + 2 := by
    intro s hs
    rcases Finset.mem_insert.1 hs with h_s_q_le_eta | hs
    · rw [h_s_q_le_eta]
      linarith [dist_triangle (h Q) ((E'.h W.mass).support_pair ((Q : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), 1))
        ((k : ℝ≥0) • c.core_morphism_map (D.filter_set_def (upper_bound_function_additive_combinatorics_sieve k f) (fun ω => e₁ ω + (Q : ZMod p) * e₂ ω) ⊞₂
          D.filter_set_def (f - upper_bound_function_additive_combinatorics_sieve k f) e₂)), box_extension_bound Q]
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      linarith [boolean_component_weight v, box_extension_bound (-((v : ℕ) : ℤ)), dist_triangle (h (-((v : ℕ) : ℤ)))
        ((E'.h W.mass).support_pair (((-((v : ℕ) : ℤ) : ℤ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), 1))
        ((k : ℝ≥0) • c.core_morphism_map (D.filter_set_def (upper_bound_function_additive_combinatorics_sieve k f) (fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ⊞₂
          D.filter_set_def (f - upper_bound_function_additive_combinatorics_sieve k f) e₂))]
  refine ⟨h_approx_bound_11, ?_⟩
  obtain ⟨T, ht_def⟩ : ∃ T : ℤ → c.W'.M.F, ∀ s : ℤ,
      T s = D.filter_set_def (upper_bound_function_additive_combinatorics_sieve k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂ D.filter_set_def (f - upper_bound_function_additive_combinatorics_sieve k f) e₂ :=
    ⟨_, fun _ => rfl⟩
  simp only [← ht_def] at h_approx_bound_11
  have hint : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, g μ ≤ f μ) →
      Integrable (fun μ => (g μ : ℝ) ^ 2) (inverse_measure_on_Ico p) := by
    intro g hgm hgf
    refine Integrable.mono' (integrable_const (l ^ 2)) (hgm.coe_nnreal_real.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    have h1 : (g μ : ℝ) ≤ f μ := by exact_mod_cast hgf μ
    have h0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [hfl μ]
  have i_two_ge_one := hint _ hf'.1 (truncation_partition_and_conditional_expectation.approx_le_density k f)
  have alpha_plus_three_le_two_pow_i_two := hint _ hr.1 fun μ => (tsub_le_self : f μ - upper_bound_function_additive_combinatorics_sieve k f μ ≤ f μ)
  have hsq : ∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p + ∫ μ, ((f - upper_bound_function_additive_combinatorics_sieve k f) μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p ≤ 4 * l ^ 2 := by
    rw [← integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two]
    refine le_trans (integral_mono (i_two_ge_one.add alpha_plus_three_le_two_pow_i_two) (hint f hf.1 fun _ => le_rfl) fun μ => ?_) hf2
    have coroot_commutes_with_other_e := truncation_partition_and_conditional_expectation.approx_le_density k f μ
    have h0 : (0 : ℝ) ≤ upper_bound_function_additive_combinatorics_sieve k f μ := (upper_bound_function_additive_combinatorics_sieve k f μ).2
    have h1 : (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) ≤ f μ := by exact_mod_cast coroot_commutes_with_other_e
    simp only [Pi.add_apply, Pi.sub_apply, NNReal.coe_sub coroot_commutes_with_other_e]
    nlinarith
  have norm_sq_eq_2 : ∀ s : ℤ, norm_from_origin (T s) ^ 2 =
      ∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p + ∫ μ, ((f - upper_bound_function_additive_combinatorics_sieve k f) μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p := by
    intro s
    rw [ht_def, cone_orthogonality_norms.cone_norm_squared_additivity D he (s : ZMod p) hf' hr, hm]
  have norm_eq_self_2 : ∀ s : ℤ, norm_from_origin (T s) ≤ 2 * l := by
    intro s
    have := norm_sq_eq_2 s
    nlinarith [norm_nonneg_normed_cone_structure_3 (T s)]
  have h_n_le_x : ∀ v : Fin k, norm_from_origin (c.core_morphism_map (D.filter_set_def f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ 2 * l := by
    intro v
    rw [(c.embedding_preserves_gram_and_norm _ 0).2, has_deriv_at_smul_single v]
    have key : norm_from_origin (D.filter_set_def f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ^ 2 ≤ 4 * l ^ 2 := by
      rw [← norm_sq_eq_sq_norm, D.invariant_x hf hf (cone_orthogonality_norms.single_update_comb_eq he ((((-((v : ℕ) : ℤ)) : ℤ) : ZMod p))).fst_2, hm]
      calc ∫ μ, ((f μ : ℝ) * f μ) ∂inverse_measure_on_Ico p = ∫ μ, (f μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p := by simp only [sq]
        _ ≤ 4 * l ^ 2 := hf2
    nlinarith [norm_nonneg_normed_cone_structure_3 (D.filter_set_def f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω)]
  have h_conv_identity : ∀ v : Fin k, inner_product_form (c.core_morphism_map (D.filter_set_def f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω))
      ((k : ℝ≥0) • c.core_morphism_map (T (-((v : ℕ) : ℤ)))) = k * ∫ μ, ((f μ : ℝ) * upper_bound_function_additive_combinatorics_sieve k f μ) ∂inverse_measure_on_Ico p := by
    intro v
    rw [inner_smul_right_normed_cone_structure, (c.embedding_preserves_gram_and_norm _ _).1, has_deriv_at_smul_single v, ht_def, cone_orthogonality_norms.cone_inner_product_integral_formula D he _ hf hf' hr, hm,
      NNReal.coe_natCast]
  have h_sep : norm_from_origin ((k : ℝ≥0) • c.core_morphism_map (T Q)) ^ 2 =
      (k : ℝ) ^ 2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p + ∫ μ, ((f - upper_bound_function_additive_combinatorics_sieve k f) μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p) := by
    rw [norm_smul_nnreal, (c.embedding_preserves_gram_and_norm _ 0).2, mul_pow, norm_sq_eq_2, NNReal.coe_natCast]
  have norm_core_morphism_bound : ∀ s : ℤ, norm_from_origin ((k : ℝ≥0) • c.core_morphism_map (T s)) ≤ k * (2 * l) := by
    intro s
    rw [norm_smul_nnreal, (c.embedding_preserves_gram_and_norm _ 0).2, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left (norm_eq_self_2 s) (by positivity)
  have gen : ∀ (off_diagonal_block hh X Y : W.M.F) (I : ℝ), inner_product_form X Y = I → dist off_diagonal_block X ≤ δ → dist hh Y ≤ k * δ + 2 →
      norm_from_origin X ≤ 2 * l → norm_from_origin Y ≤ k * (2 * l) →
      inner_product_form off_diagonal_block hh ≤ I + ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) := by
    intro off_diagonal_block hh X Y I hI h_weight_eq h_denom_bound_2 h_norm_bound_29 h_norm_bound_28
    have e1 := inner_lipschitz_in_second_arg off_diagonal_block hh Y
    have e2 := inner_lipschitz_in_second_arg Y off_diagonal_block X
    rw [inner_symm_normed_cone_structure Y off_diagonal_block, inner_symm_normed_cone_structure Y X] at e2
    have hnz : norm_from_origin off_diagonal_block ≤ 2 * l + δ := by
      have : norm_from_origin off_diagonal_block ≤ norm_from_origin X + dist off_diagonal_block X := by
        unfold norm_from_origin
        linarith [dist_triangle off_diagonal_block X 0]
      linarith
    have p1 : norm_from_origin off_diagonal_block * dist hh Y ≤ (2 * l + δ) * (k * δ + 2) :=
      mul_le_mul hnz h_denom_bound_2 dist_nonneg (by linarith)
    have p2 : norm_from_origin Y * dist off_diagonal_block X ≤ k * (2 * l) * δ :=
      mul_le_mul h_norm_bound_28 h_weight_eq dist_nonneg (by positivity)
    linarith
  have pair_set_from_generators : ∀ hh Y : W.M.F, dist hh Y ≤ k * δ + 2 → norm_from_origin Y ≤ k * (2 * l) →
      norm_from_origin Y ^ 2 - norm_from_origin hh ^ 2 ≤ 2 * (k * δ + 2) * (k * (2 * l)) := by
    intro hh Y h_denom_bound_2 h_norm_bound_28
    have ha := norm_nonneg_normed_cone_structure_3 Y
    have hb := norm_nonneg_normed_cone_structure_3 hh
    have ht : norm_from_origin Y - norm_from_origin hh ≤ k * δ + 2 := by
      have : norm_from_origin Y ≤ norm_from_origin hh + dist Y hh := by
        unfold norm_from_origin
        linarith [dist_triangle Y hh 0]
      rw [dist_comm] at this
      linarith
    have q_bracket_bound := mul_le_mul_of_nonneg_left ht ha
    have pm_identity := mul_le_mul_of_nonneg_left h_norm_bound_28 (by positivity : (0 : ℝ) ≤ 2 * (k * δ + 2))
    nlinarith [sq_nonneg (norm_from_origin Y - norm_from_origin hh)]
  have h_val_nonzero_in_set : ∀ v : Fin k, -((v : ℕ) : ℤ) ∈
      insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
    fun v => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have h_sum_bound_11 : ∑ v : Fin k, inner_product_form (z v) (h (-((v : ℕ) : ℤ))) ≤
      ∑ _v : Fin k, (k * ∫ μ, ((f μ : ℝ) * upper_bound_function_additive_combinatorics_sieve k f μ) ∂inverse_measure_on_Ico p +
        ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ)) :=
    Finset.sum_le_sum fun v _ =>
      gen _ _ _ _ _ (h_conv_identity v) (evaluation_degree_bound_weighted_homogeneity_evaluation_integral v) (h_approx_bound_11 _ (h_val_nonzero_in_set v)) (h_n_le_x v) (norm_core_morphism_bound _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_sum_bound_11
  have h_intro_26 := pair_set_from_generators (h Q) _ (h_approx_bound_11 Q (Finset.mem_insert_self _ _)) (norm_core_morphism_bound Q)
  rw [h_sep] at h_intro_26
  have gram_det_result := integral_identity_additive_combinatorics_sieve k hf
  have hnum : (k : ℝ) * ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) + 2 * (k * δ + 2) * (k * (2 * l)) ≤
      20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
    have hA : (k : ℝ) * δ + 2 ≤ k * (δ + 2) := by nlinarith
    have q_bracket_bound : (k : ℝ) * (2 * l + δ) * (k * δ + 2) ≤ k * (2 * l + δ) * (k * (δ + 2)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have pm_identity : (k * δ + 2) * (2 * (k * (2 * l))) ≤ (k * (δ + 2)) * (2 * (k * (2 * l))) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have ev_negation_identity : (2 * l + δ) * (δ + 2) + 2 * l * δ + 4 * l * (δ + 2) ≤ 20 * (δ + 2) * (l + δ + 2) := by
      nlinarith
    have four_arg_typed_product := mul_le_mul_of_nonneg_left ev_negation_identity (sq_nonneg (k : ℝ))
    nlinarith
  linarith

end additive_combinatorics_sieve
