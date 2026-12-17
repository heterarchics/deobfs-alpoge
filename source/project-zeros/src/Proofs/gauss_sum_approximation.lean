module
public import Proofs.convolution_sieve_hypotheses
public import Proofs.smoothed_fourier_convolution_bound
public import Proofs.shifted_convolution_lifts
public import Proofs.pair_cone_evaluation_properties
public import Proofs.cone_cross_entropy_bound
public import Proofs.cone_distance_identity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {good_points_density : zeta_measure_structure D} {n : ℕ}
  {convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset pair_index_type_entropy_decomposition_determinant}
  {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η h_complexity_nn ζ : ℝ}

theorem zero_maps_to_zero_one_point :
    onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  show OnePoint.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp only [OnePoint.map]
  exact congrArg Option.some (map_zero _)

omit [W.IsDense] in
theorem zero_index_decomposition (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) :
    cone_construction_cone_evaluation_decomposition_2 good_points_density n a c E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = mollifier_function_construction good_points_density n a E₁ ⊞₂ mollifier_function_construction good_points_density n c E₂ := by
  have h : one_point_linear_combo (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₁ := by
    funext ω
    show E₁ ω + (((0 : ZMod p).val : ℕ) : ZMod (p ^ n)) * E₂ ω = E₁ ω
    simp
  show mollifier_function_construction good_points_density n a (one_point_linear_combo E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) ⊞₂
    mollifier_function_construction good_points_density n c (one_point_swap_combo E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) = _
  rw [h]
  rfl

theorem boxsum_norm_bound (F : sieve_hypotheses_structure good_points_density n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_complexity_nn ζ) :
    norm_from_origin (mollifier_function_construction good_points_density n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction good_points_density n (base_error_term e om) convolution_arg) ≤ 6 * M ^ 2 := by
  have hb := for_composite_functions F.hyps
  have h1 := F.hSM
  have h2 := F.hn
  have h3 := F.hM
  refine convolution_smoothed_fourier_bound good_points_density F.hw F.hM F.hn F.hnp hb.1 hb.2 (fun i μ => ?_) (fun i μ => ?_) F.unit_interval_measure
  · have := (uniform_bound_by_S_plus_n_plus_two F.hyps i μ).2.2.2.2.2.2.2.2.1
    show (additive_combinatorics_sieve.scaled_error_bound_gamma (adjusted_difference t lam) e om i μ : ℝ) ≤ 4 * M
    linarith
  · have := (uniform_bound_by_S_plus_n_plus_two F.hyps i μ).2.2.2.2.2.2.2.2.2
    show (additive_combinatorics_sieve.error_bound_no_gamma e om i μ : ℝ) ≤ 4 * M
    linarith

theorem pair_sum_fourth_power_bound (F : sieve_hypotheses_structure good_points_density n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_complexity_nn ζ) :
    cross_sum_p_adic p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + cross_sum_p_adic p n (base_error_term e om) (base_error_term e om) ≤ 36 * M ^ 4 := by
  have hb := for_composite_functions F.hyps
  have h := Cone.step_function_structure_matrix_step_filtration_foundations.norm_squared_formula_cone_pair_construction_and_distance good_points_density (a := composition_measurable_bounded_integrals t lam e om) (c := base_error_term e om) hb.1 hb.2 F.unit_interval_measure
    ((0 : ZMod p) : OnePoint (ZMod p))
  rw [zero_index_decomposition] at h
  have reduction_coordinate_height_dichotomy := boxsum_norm_bound F
  have h0 := norm_nonneg_normed_cone_structure_3 (mollifier_function_construction good_points_density n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction good_points_density n (base_error_term e om) convolution_arg)
  rw [← h]
  calc norm_from_origin (mollifier_function_construction good_points_density n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction good_points_density n (base_error_term e om) convolution_arg) ^ 2 ≤ (6 * M ^ 2) ^ 2 := by gcongr
    _ = 36 * M ^ 4 := by ring

theorem indep_exists_structure (g : equiv_relabeling_as_monodromy_matrix) : (⟨g, I₀⟩ : partition_block).tag_negate W = g • indexed_module_construction W I₀ := rfl

theorem to_nn_real_shift (he : 0 ≤ e) : (langlands_T_sequence_bounds.sigma_r_V e).toNNReal = 1 / 2 + e.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by unfold langlands_T_sequence_bounds.sigma_r_V; positivity)]
  simp [langlands_T_sequence_bounds.sigma_r_V, Real.coe_toNNReal _ he]

theorem main_distance_bound_additive_combinatorics_sieve (F : sieve_hypotheses_structure good_points_density n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_complexity_nn ζ)
    (θ : (Bool × Fin H') × G) (Z : W.M.F) (one_point_weighted_sum_probabilistic_independence_bounds : dist (kernel_quotient_path_construction W (combined_modular_function_with_weight Y N' (indexing_map_density_and_fiber_bounds.slope_at_prime Y H' θ.1))) Z ≤ η) :
    dist (combined_measure_element good_points_density n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G θ)
      (t.toNNReal • ((convolution_of_two_measures good_points_density n om convolution_arg_2 convolution_arg ⊞₂ Z) ⊞₂ (1 / 2 + e.toNNReal) • ((θ.2 : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))) ≤
      t * η := by
  have ht := F.ht
  unfold combined_measure_element
  rw [normed_smul_metric_space.dist_smul_nnreal, Real.coe_toNNReal _ (by linarith)]
  have h1 := op_lipschitz (convolution_of_two_measures good_points_density n om convolution_arg_2 convolution_arg ⊞₂ kernel_quotient_path_construction W (combined_modular_function_with_weight Y N' (indexing_map_density_and_fiber_bounds.slope_at_prime Y H' θ.1)))
    ((1 / 2 + e.toNNReal) • ((θ.2 : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)) (convolution_of_two_measures good_points_density n om convolution_arg_2 convolution_arg ⊞₂ Z)
    ((1 / 2 + e.toNNReal) • ((θ.2 : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))
  have h2 := op_lipschitz (convolution_of_two_measures good_points_density n om convolution_arg_2 convolution_arg) (kernel_quotient_path_construction W (combined_modular_function_with_weight Y N' (indexing_map_density_and_fiber_bounds.slope_at_prime Y H' θ.1))) (convolution_of_two_measures good_points_density n om convolution_arg_2 convolution_arg) Z
  rw [dist_self] at h1 h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem existence_approximation_within_eta (F : sieve_hypotheses_structure good_points_density n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_complexity_nn ζ)
    (θ : (Bool × Fin H') × G) :
    ∃ y : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 y ∧ dist (combined_measure_element good_points_density n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G θ)
      (t.toNNReal • (((mollifier_function_construction good_points_density n (om_plus_one_truncated om n)
          (fun o => convolution_arg_2 o + ((indexing_map_density_and_fiber_bounds.slope_at_prime Y H' θ.1 : ℤ) : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction good_points_density n om convolution_arg) ⊞₂ y) ⊞₂
        (langlands_T_sequence_bounds.sigma_r_V e).toNNReal • (⟨(θ.2 : equiv_relabeling_as_monodromy_matrix), I₀⟩ : partition_block).tag_negate W)) ≤ t * η := by
  have hom : decreasing_truncated_sequence_prop n om := by
    refine Cone.cone_monotonicity_and_distance_bounds.property_upward_closed F.hyps.iterative_join ?_
    have h1 := F.hyps.h_threshold_8
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.chain_edge_lengths_positive; positivity
    exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  rw [indep_exists_structure, to_nn_real_shift F.hyps.chain_edge_lengths_positive.le]
  have h_bound_le_y : (p : ℤ) - Y ≤ H' := by
    have h1 : (p : ℝ) - Y ≤ H' := by
      have := mul_le_mul_of_nonneg_right F.hζ (Nat.cast_nonneg (α := ℝ) H')
      linarith [F.p_minus_y_bound]
    exact_mod_cast h1
  have y_le_p : (Y : ℤ) ≤ p := by exact_mod_cast F.y_le_p
  have hj := θ.1.2.isLt
  rcases hb : θ.1.1 with _ | _
  · have boolean_component_weight : indexing_map_density_and_fiber_bounds.slope_at_prime Y H' θ.1 = (θ.1.2 : ℤ) + 1 := by simp [indexing_map_density_and_fiber_bounds.slope_at_prime, hb]
    obtain ⟨valuation_integral_closure_galois⟩ := F.edges ((θ.1.2 : ℤ) + 1) (abs_le.mpr ⟨by    omega, by omega⟩)
      (abs_le.mpr ⟨by omega, by omega⟩)
    have hl : Loc valuation_integral_closure_galois.graded_element := valuation_integral_closure_galois.lifted_pairs_measurable.1.1.comp Prod.snd
    refine ⟨kernel_quotient_path_construction W valuation_integral_closure_galois.graded_element, (W_Z_satisfies_predicate hl).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hl, ?_⟩
    rw [boolean_component_weight, ← (valuation_integral_closure_galois.convolution_shift_identity_lifted_convolution_and_cone_approximation good_points_density F.hw hom F.unit_interval_measure).1, shift_invariant_convolution good_points_density F.unit_interval_measure hom]
    exact main_distance_bound_additive_combinatorics_sieve F θ _ (by rw [boolean_component_weight]; exact valuation_integral_closure_galois.Z_satisfies_relation)
  · have boolean_component_weight : indexing_map_density_and_fiber_bounds.slope_at_prime Y H' θ.1 = (Y : ℤ) + θ.1.2 + 1 - p + p := by simp [indexing_map_density_and_fiber_bounds.slope_at_prime, hb]
    obtain ⟨valuation_integral_closure_galois⟩ := F.edges ((Y : ℤ) + θ.1.2 + 1 - p) (abs_le.mpr ⟨by omega, by omega⟩)
      (abs_le.mpr ⟨by omega, by omega⟩)
    have hl : Loc valuation_integral_closure_galois.lifted_pair_second := valuation_integral_closure_galois.lifted_pairs_measurable.2.1.comp Prod.snd
    have height_product_bound_height_invariance_and_dependence := (valuation_integral_closure_galois.convolution_shift_identity_lifted_convolution_and_cone_approximation good_points_density F.hw hom F.unit_interval_measure).2
    have box_extension_bound := valuation_integral_closure_galois.valuation_inequality_via_constant_substitution
    refine ⟨kernel_quotient_path_construction W valuation_integral_closure_galois.lifted_pair_second, (W_Z_satisfies_predicate hl).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hl, ?_⟩
    rw [boolean_component_weight, ← height_product_bound_height_invariance_and_dependence, shift_invariant_convolution good_points_density F.unit_interval_measure hom]
    exact main_distance_bound_additive_combinatorics_sieve F θ _ (by rw [boolean_component_weight]; exact box_extension_bound)

end additive_combinatorics_sieve
