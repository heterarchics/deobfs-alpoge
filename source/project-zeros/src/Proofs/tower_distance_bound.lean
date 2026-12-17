module
public import Proofs.decomposition_strategy_data
public import Proofs.entropy_scaling_bounds
public import Proofs.smoothness_distribution_transfer
public import Proofs.gauss_sum_negation_bound
public import Proofs.approximation_transfer_2
public import Proofs.tower_transform_y_functional
public import Proofs.crt_distance_bound
public import Proofs.independent_pairing_ops
public import Proofs.normed_cone_structure
public import Proofs.geodesic_convexity_inequality
public import Proofs.inner_product_boxplus_ops
public import Proofs.convolution_measurable_entropy
public import Proofs.convex_cone_partial_sums
public import Proofs.group_action_independence
public import Proofs.conditional_expectation
public import Proofs.admissible_density_projection
public import Proofs.weighted_integral_cone
public import Proofs.sieve_constant_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

set_option maxHeartbeats 800000 in
theorem tower_distance_bound (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam)
    {special_elem : structure_with_cell_distance_bound w sc q ((1 - lam) • g')} {h_cell_distance_bound : structure_with_cell_distance_bound w sc q' ((1 - lam) • g)}
    {h_special_elem : structure_with_cell_distance_bound w sc q' ((1 - lam) • g')} {h_special_elements : structure_with_cell_distance_bound w sc q ((1 - lam) • g)}
    (special_elements : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main special_elem) (hbound_2 : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_cell_distance_bound) (last_pair : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_special_elem) (h_last_pair : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_special_elements)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_cell_distance_bound.Y X' ⊞₂
        (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X'))
      (h_special_elem.Y X' ⊞₂ h_special_elements.Y Z) ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
  classical
  have hT := H.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  obtain ⟨implies_euclidean_plane, h_moment_bound, lie_adj_intertwining⟩ := scaling_entropy_modular_bounds.moment_six_bounds hT
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := uniform_random_variable.fst_2 (E' := X') h_subset_4
  have hX' : uniform_random_variable X' := uniform_random_variable.snd (E := Z) h_subset_4
  have hI : Indep Z X' := uniform_random_variable.indep_2 h_subset_4
  obtain ⟨Q, h_log_height_nonneg_2, h_mem_3, hq_bound, h_log_bound_24⟩ :=
    scaling_entropy_modular_bounds.exists_large_natural_with_log_bound_scaling_entropy_modular_bounds h_sc_lower_bound H.beta_T_bounds (Nat.pos_of_ne_zero (NeZero.ne q)) H.nonzero_label
  haveI : NeZero Q := ⟨h_log_height_nonneg_2.ne'⟩
  have h_approximation_conditions_2 : w.field_sieve_data sc Q ((1 - lam) • g') :=
    ((H.theorem_sieve_with_prime_q0 _ (scaling_entropy_modular_bounds.scalar_mul_preserves_bound H.iterative_join.2.2.1 _) (scaling_entropy_modular_bounds.scaling_preserves_property_b H.tiles.2.2.1 _)
      (scaling_entropy_modular_bounds.scaled_g_prime_bounded_by_top H)).1 Q hq_bound h_log_bound_24).some
  have h_approx_cond_2 : w.field_sieve_data sc Q top := ((H.theorem_sieve_with_prime_q0 top H.iterative_join.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q hq_bound h_log_bound_24).some
  have hA := scaling_entropy_modular_bounds.entropy_bound_by_T_power hT h_approx_cond_2 (scaling_entropy_modular_bounds.scalar_mul_preserves_bound H.iterative_join.2.2.1 (1 - lam)).1
    (scaling_entropy_modular_bounds.scaled_g_prime_bounded_by_top H)
  have hB := scaling_entropy_modular_bounds.entropy_bound_by_T_power hT h_approx_cond_2 (scaling_entropy_modular_bounds.scalar_mul_preserves_bound H.iterative_join.2.1 (1 - lam)).1
    (scaling_entropy_modular_bounds.scaled_g_bounded_by_top H)
  have h_approx_cond_14 : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V →
      uniform_random_variable fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (scaling_entropy_modular_bounds.joint_independence_decomposition_scaling_entropy_modular_bounds (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  have hfst : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V → uniform_random_variable fun o => (V o).1 :=
    fun V hV => uniform_random_variable.fst_2 (E' := fun o => (V o).2) hV
  have hsnd : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V → uniform_random_variable fun o => (V o).2 :=
    fun V hV => uniform_random_variable.snd (E := fun o => (V o).1) hV
  let y_coord : approximation_data_field_sieve_construction w (ZMod q × ZMod q') :=
    special_elem.toapproximation_data_field_sieve_construction.preimage_2 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) h_approx_cond_14
  let filtered_measure : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := add y_coord (h_cell_distance_bound.toapproximation_data_field_sieve_construction.preimage_2 Prod.snd hsnd)
  let norm_map_x : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := (h_special_elements.toapproximation_data_field_sieve_construction.preimage_2 Prod.fst hfst).smul 2
  let sup_over_finset : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := y_coord.smul 2
  have hN1 : corner_distance_structure filtered_measure sup_over_finset (Real.sqrt (weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g') ((1 - lam) • g') +
      weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (scaling_entropy_modular_bounds.distance_bound_same_modulus special_elements hbound_2 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have hN2 : corner_distance_structure filtered_measure norm_map_x (Real.sqrt (weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g') ((1 - lam) • g') +
      weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * zmod_equidistribution_main.sieve_decay_power sc 2)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (scaling_entropy_modular_bounds.distance_bound_cross_modulus H special_elements hbound_2 h_last_pair (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have s1 := corner_distance_structure.single_step 2 Prod.fst Prod.snd hN1 (shifted_pair Z X') h_subset_4
  have s2 := corner_distance_structure.single_step 2 Prod.fst Prod.snd hN2 (shifted_pair Z X') h_subset_4
  have lift_upper_half_plane : (single_step 2 Prod.fst Prod.snd filtered_measure).Y (shifted_pair Z X') =
      step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_cell_distance_bound.Y X' ⊞₂
        (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') := rfl
  have teichmuller_lift_one_teichmuller_lift_aggregation : (single_step 2 Prod.fst Prod.snd norm_map_x).Y (shifted_pair Z X') = (2 : ℝ≥0) • h_special_elements.Y Z :=
    (transform_Y_invariant_under_indep_decomp (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) norm_map_x (shifted_pair Z X')
      h_subset_4 hI (x := (2 : ℝ≥0) • h_special_elements.Y Z) (x' := 0) (sieve_projection_bounds.scalar_mul_preserves_vanishing (h_special_elements.fix Z one_point_weighted_sum_probabilistic_independence_bounds) 2) (zero_fixes_every_X _)
      (by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h_special_elements.mean Z one_point_weighted_sum_probabilistic_independence_bounds, mul_zero]) zero_mean_is_zero (by rw [entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right]; rfl)).trans rfl
  have C_times_plus_T_pow : (single_step 2 Prod.fst Prod.snd sup_over_finset).Y (shifted_pair Z X') =
      (2 : ℝ≥0) • (single_step 1 Prod.fst Prod.snd y_coord).Y (shifted_pair Z X') := by
    have h := transform_Y_smul_compat (w := w) 1 2 (by norm_num) Prod.fst Prod.snd y_coord (shifted_pair Z X') h_subset_4
    rwa [mul_one] at h
  have eA : (single_step 1 Prod.fst Prod.snd y_coord).Y (shifted_pair Z X') =
      step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') := rfl
  have h3 := scaling_entropy_modular_bounds.distance_bound_with_torshift H h_mem_3 h_log_bound_24 h_approximation_conditions_2 special_elements last_pair h_subset_4
  rw [← eA] at h3
  rw [← lift_upper_half_plane]
  have iterate_99 := abs_le.mp (last_pair.sq_norm_eq_integral_sq X' hX')
  have ny := abs_le.mp (h_last_pair.sq_norm_eq_integral_sq Z one_point_weighted_sum_probabilistic_independence_bounds)
  have hx2 := sq_nonneg (norm_from_origin (h_special_elem.Y X'))
  have hy2 := sq_nonneg (norm_from_origin (h_special_elements.Y Z))
  have sc_t_nonneg : 0 ≤ 1 / sc.T := by positivity
  have h_inv_scale_le_one : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; linarith
  have pm_identity : 2 / sc.T = 2 * (1 / sc.T) := by ring
  have pointwise_has_witness : 6 / sc.T = 6 * (1 / sc.T) := by ring
  have bounded_solvability : 8 / sc.T = 8 * (1 / sc.T) := by ring
  have h_div_eq_mul_inv_2 : 200 / sc.T = 200 * (1 / sc.T) := by ring
  have hS0 : 0 ≤ weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g') ((1 - lam) • g') +
      weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T := by linarith [iterate_99.2, ny.2]
  have he0 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := Real.rpow_nonneg valuation_subring_integral.le _
  have s_pow_20_pos : 0 ≤ weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g') ((1 - lam) • g') +
      weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * zmod_equidistribution_main.sieve_decay_power sc 2 := by linarith
  have d1 : dist ((single_step 2 Prod.fst Prod.snd filtered_measure).Y (shifted_pair Z X')) ((2 : ℝ≥0) • h_special_elem.Y X') ≤
      Real.sqrt (weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g') ((1 - lam) • g') +
        weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) +
        2 * (zmod_equidistribution_main.sieve_decay_power sc 2 + (2 / sc.T + 100 * sc.e)) := by
    have hs : dist ((single_step 2 Prod.fst Prod.snd sup_over_finset).Y (shifted_pair Z X')) ((2 : ℝ≥0) • h_special_elem.Y X') ≤
        2 * (zmod_equidistribution_main.sieve_decay_power sc 2 + (2 / sc.T + 100 * sc.e)) := by
      rw [C_times_plus_T_pow, normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
      push_cast
      linarith [h3]
    linarith [dist_triangle ((single_step 2 Prod.fst Prod.snd filtered_measure).Y (shifted_pair Z X'))
      ((single_step 2 Prod.fst Prod.snd sup_over_finset).Y (shifted_pair Z X')) ((2 : ℝ≥0) • h_special_elem.Y X'), s1]
  have d2 : dist ((single_step 2 Prod.fst Prod.snd filtered_measure).Y (shifted_pair Z X')) ((2 : ℝ≥0) • h_special_elements.Y Z) ≤
      Real.sqrt (weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g') ((1 - lam) • g') +
        weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * zmod_equidistribution_main.sieve_decay_power sc 2) := by
    rw [← teichmuller_lift_one_teichmuller_lift_aggregation]
    exact s2
  have hxy : inner_product_form (h_special_elem.Y X') (h_special_elements.Y Z) = 0 := by
    rw [inner_symm_normed_cone_structure]
    exact scaling_entropy_modular_bounds.orthogonality_of_independent_y h_special_elements h_special_elem one_point_weighted_sum_probabilistic_independence_bounds hX' hI
  have d3 : 4 * (weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g') ((1 - lam) • g') +
      weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) ((1 - lam) • g)) - 8 / sc.T ≤
      dist ((2 : ℝ≥0) • h_special_elem.Y X') ((2 : ℝ≥0) • h_special_elements.Y Z) ^ 2 := by
    rw [normed_smul_metric_space.dist_smul_eq_mul_dist_v2, mul_pow, dist_sq_expansion_normed_cone_structure, hxy]
    push_cast
    linarith [iterate_99.1, ny.1]
  have hmid : h_special_elem.Y X' ⊞₂ h_special_elements.Y Z = katet_metric_space.mid ((2 : ℝ≥0) • h_special_elem.Y X') ((2 : ℝ≥0) • h_special_elements.Y Z) := by
    rw [midpoint_eq_half_midpoint_sum, ← smul_dist_add, smul_smul]
    norm_num
  have derivation_valuation_transfer_from_hypotheses := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann ((2 : ℝ≥0) • h_special_elem.Y X') ((2 : ℝ≥0) • h_special_elements.Y Z)
    ((single_step 2 Prod.fst Prod.snd filtered_measure).Y (shifted_pair Z X'))
  rw [← hmid] at derivation_valuation_transfer_from_hypotheses
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hss : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have hr0 : 0 ≤ Real.sqrt (weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g') ((1 - lam) • g') +
      weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) := Real.sqrt_nonneg _
  have h_r_le_r_prime := Real.sq_sqrt hS0
  have entropy_subadditive_bound := Real.sq_sqrt s_pow_20_pos
  have norm_inv_two_real_le_one : Real.sqrt (weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g') ((1 - lam) • g') +
      weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
    by_contra hc
    push_neg at hc
    have h4 := mul_self_lt_mul_self (by positivity) hc
    have h5 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le hs1 hs1
    have h_q_prime_prop : 2 / sc.T = 2 * (1 / sc.T) := by ring
    nlinarith
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have moller_character_formula : 0 ≤ dist ((single_step 2 Prod.fst Prod.snd filtered_measure).Y (shifted_pair Z X')) ((2 : ℝ≥0) • h_special_elem.Y X') := dist_nonneg
  have modular_diff_hyp : 0 ≤ dist ((single_step 2 Prod.fst Prod.snd filtered_measure).Y (shifted_pair Z X')) ((2 : ℝ≥0) • h_special_elements.Y Z) := dist_nonneg
  have D1 := mul_self_le_mul_self moller_character_formula d1
  have D2 := mul_self_le_mul_self modular_diff_hyp d2
  have h_delta_nonneg_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 + (2 / sc.T + 100 * sc.e) := by
    linarith [dist_nonneg (x := (single_step 1 Prod.fst Prod.snd y_coord).Y (shifted_pair Z X')) (y := h_special_elem.Y X')]
  have hδ2 : zmod_equidistribution_main.sieve_decay_power sc 2 + (2 / sc.T + 100 * sc.e) ≤ 2 * zmod_equidistribution_main.sieve_decay_power sc 2 := by linarith
  have ceiling_quotient_formula := mul_le_mul hδ2 norm_inv_two_real_le_one hr0 (by positivity)
  have degree_formula_local_embedding_approximation := mul_le_mul hδ2 hδ2 h_delta_nonneg_3 (by positivity)
  have unit_shift_lemma : zmod_equidistribution_main.sieve_decay_power sc 2 * zmod_equidistribution_main.sieve_decay_power sc 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_left (h_moment_bound.trans hs1) he0
  have pair_four_eq_neg_2 : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 * sc.T ^ (1 / 2000 : ℝ) := le_mul_of_one_le_right he0 hs1
  have hD : dist ((single_step 2 Prod.fst Prod.snd filtered_measure).Y (shifted_pair Z X')) (h_special_elem.Y X' ⊞₂ h_special_elements.Y Z) ^ 2 ≤
      zmod_equidistribution_main.sieve_decay_power sc 3 ^ 2 := by
    linarith
  have t_pow_bound_2 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := Real.rpow_nonneg valuation_subring_integral.le _
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self t_pow_bound_2 hc
  nlinarith [hD]

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation
