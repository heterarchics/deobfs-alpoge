module

public import Proofs.scaled_convolution_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.scaled_convolution_norm
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds probabilistic_independence_bounds.modular_pair_constructions
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l η' l' : ℝ} {D : dense_data_structure W} {G : modular_function_space W j}

def operator_T_N_F_good_function_structure (O : valuation_lift_structure D η l G) (η' l' : ℝ) (a b : finsupp_zmod_p_pow p j) : O.T.N.F :=
  upper_bound_nnreal η' l' • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (min_gap_nnreal η' l') (reduce_mod_p_probabilistic_independence_bounds_3 a)
def W_M_F_construction_good_function_structure (D : dense_data_structure W) (η l : ℝ) (j : ℕ) (η' l' : ℝ) : W.M.F :=
  sup_value D η l j (upper_bound_nnreal η' l') (min_gap_nnreal η' l') (modular_function_lifted_from_index p j 0) ⊞₂ sup_value D η l j (upper_bound_nnreal η' l') 0 (modular_function_lifted_from_index p j 1)

variable [W.IsDense] (O : valuation_lift_structure D η l G) (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem norm_squared_of_pair_with_integral : norm_from_origin (operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) ^ 2 =
    upper_bound_nnreal η' l' ^ 2 * (2 * (j * log_ratio_expr η)) + ∫ μ, (min_gap_nnreal η' l' μ * min_gap_nnreal η' l' μ : ℝ) ∂inverse_measure_on_Ico p := by
  have hψ := min_gap_measure_property (p := p) η' l'
  rw [scaled_convolution_norm.operator_T_N_F_good_function_structure, norm_sq_expansion, norm_smul_nnreal, mul_pow, norm_squared_of_commutator O h hG, ← norm_sq_eq_sq_norm (O.Z.F _ _),
    O.Z.f_f_inner_product hψ hψ (teichmuller_nonzero 0), O.pushforward_measure h hG, inner_smul_left_nnreal,
    ((commutator_in_subgroup O h hG (teichmuller_nonzero 0) (teichmuller_nonzero 1)).weighted_step_function hψ).1 _ (teichmuller_nonzero 0)]
  ring
omit hG in
theorem squared_norm_identity_variant : norm_from_origin (W_M_F_construction_good_function_structure D η l j η' l') ^ 2 =
    upper_bound_nnreal η' l' ^ 2 * (2 * (j * log_ratio_expr η)) + ∫ μ, (min_gap_nnreal η' l' μ * min_gap_nnreal η' l' μ : ℝ) ∂inverse_measure_on_Ico p := by
  have hψ := min_gap_measure_property (p := p) η' l'
  have h0 : measurable_bdd_above_on_Ico p 0 := measurable_bdd_above_on_Ico.const 0
  rw [← norm_sq_eq_sq_norm, scaled_convolution_norm.W_M_F_construction_good_function_structure, sup_value, sup_value, (product_distribution_additive_split D (weighted_function_satisfies_condition hψ) (weighted_function_satisfies_condition h0)
    (weighted_function_satisfies_condition hψ) (weighted_function_satisfies_condition h0) (distinct_cosets_dependence_pair zero_ne_one).unit_interval_measure).2, ← sup_value, ← sup_value,
    bilinear_form_formula_probabilistic_independence_bounds_3 h hψ hψ (coset_membership_single_index 0).unit_interval_measure, bilinear_form_formula_probabilistic_independence_bounds_3 h h0 h0 (coset_membership_single_index 1).unit_interval_measure]
  simp
  ring
variable {O} (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l') {modular_pair_construction h_pair_function : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
include h'
theorem shift_preserves_approximate_property (hu : eventually_approximation_probabilistic_independence_bounds G 1 (sum_single_finsupp {0, 1} (scaled_cardinality p l')) u) (i : ℕ) :
    eventually_approximation_probabilistic_independence_bounds G 1 (sum_single_finsupp {0, 1} (upper_bound_nnreal η' l')) (shifted_filter_element j (average_gap η' l') u i) := by
  have e : sum_single_finsupp {0, 1} (upper_bound_nnreal η' l') = sum_single_finsupp {0, 1} (scaled_cardinality p l') +
      (average_gap η' l' : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [finset_pair_indicator_decomposition zero_ne_one, finset_pair_indicator_decomposition zero_ne_one, scaled_card_decomposition h', smul_add, add_add_add_comm]
    simp
  refine relation_transfer_across_spans h hG (evaluation_invariance_on_set i) ?_
  rw [e]
  exact (relation_transfer_across_spans h hG (evaluation_invariance_on_set i).symm hu).box h hG ((group_action_on_finsupp_pair h hG i).smul h hG (average_gap η' l'))
theorem restrict_parameters_to_smaller_exponent (hb : main_structural_condition p η' l' modular_pair_construction h_pair_function) (hS : MeasurableSet S) (hA : shift_join η' l' ⊆ S)
    (hu : step_function_structure_matrix_step_filtration_foundations O (scaled_cardinality p l') (S.indicator modular_pair_construction) (S.indicator h_pair_function) u) (i : ℕ) :
    norm_from_origin (operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) ^ 2 ≤
      inner_product_form (O.to_onnf_abbrev (shifted_filter_element j (average_gap η' l') u i)) (operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) := by
  have hψ := min_gap_measure_property (p := p) η' l'
  have g₀ := distinct_cosets_dependence_pair (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 g₀.unit_interval_measure
  have phi_from_scaled := commutator_in_subgroup O h hG (teichmuller_nonzero 0) (teichmuller_nonzero 1)
  set V := O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds 1) with hV
  set ψ := O.Z.F (min_gap_nnreal η' l') (reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p j)) with h_partition_cover
  set n := filter_element_from_zmod_pair W j (2 * i + 2) (2 * i + 3) with hn
  have h_product_ne_bot : -(2 * (j * log_ratio_expr η)) ≤ inner_product_form (O.to_onnf_abbrev n) V := by
    rw [hV, commutator_decomposition_under_isometry O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (bilinear_form_monotone_under_O O _ _)
    have f₀ := (group_up_property h hG).eqv.span_implies u₀
    have f₁ := (group_up_property h hG).eqv.span_implies u₁
    have par : _ + _ = _ := top_apply_eq (W := W)
      (is_implies_measurable (pair_element_is_target i) (binary_op_additivity (group_up_property h hG).eqv (group_up_property h hG).eqv g₀.unit_interval_measure))
    rw [pair_element_valuation_equals_target, (pair_element_is_target i).top, inner_symm_normed_cone_structure,
      measure_additive_on_valuation g₀.unit_interval_measure (f₀.mono (indep_left _ _)) (f₁.mono (indep_right _ _)), (indep_pair_map_add_and_orthogonal ind).1,
      indep_add_left_cancels ind (loc_implies_of_construction u₀.1) (W_Z_satisfies_predicate u₀.1) (W_Z_satisfies_predicate u₁.1) f₁, op_commutativity,
      indep_add_left_cancels ind.symm (loc_implies_of_construction u₁.1) (W_Z_satisfies_predicate u₁.1) (W_Z_satisfies_predicate u₀.1) f₀,
      (hG.G_up_properties h j.le_succ).2.2.2.2.1 _ u₀, (hG.G_up_properties h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [inner_symm_normed_cone_structure]
    linarith
  have psi_prop : -∫ μ, (min_gap_nnreal η' l' μ : ℝ) ∂inverse_measure_on_Ico p ≤ inner_product_form (O.to_onnf_abbrev n) ψ := by
    have m₀ := (O.top_val h hG hψ (transvection_even_odd_pair p j i) 0 0).2
    have m₁ := (O.top_val h hG hψ (transvection_even_odd_pair p j i) 1 0).2
    rw [(eval_swap_adds_at_two_indices i).2.2 0 (by omega) (by omega), O.pushforward_measure h hG] at m₀ m₁
    rw [hn, ← pair_element_valuation_equals_target, pair_element_valuation_decomposes _ zero_ne_one, valuation_lift_structure.to_onnf_abbrev,
      (box_map_isometry_preserves_structure h hG O.T (relation_implies_membership_modular_pair_constructions (group_action_on_finsupp h hG _ 0)) (relation_implies_membership_modular_pair_constructions (group_action_on_finsupp h hG _ 1))).2.1,
      inner_symm_normed_cone_structure]
    refine le_trans (le_of_eq ?_) (additive_pairing _ _ _)
    rw [inner_symm_normed_cone_structure, inner_symm_normed_cone_structure ψ, m₀, m₁]
    simp
  have base_exp_two_b_pow_b : scaled_cardinality p l' * (2 * (j * log_ratio_expr η)) ≤ inner_product_form V (O.to_onnf_abbrev u) := by
    rw [hu.to_onnf_abbrev]
    refine le_trans ?_ ((add_le_add le_rfl (additive_pairing _ _ _)).trans (additive_pairing _ _ _))
    rw [inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, norm_squared_of_commutator O h hG, (phi_from_scaled.weighted_step_function (hb.hp.pred_dom_indicator hS)).1 _ (by simp),
      (phi_from_scaled.weighted_step_function (hb.hm.pred_dom_indicator hS)).1 _ (by simp)]
    simp
  have n_complement : ∫ μ, (min_gap_nnreal η' l' μ * min_gap_nnreal η' l' μ : ℝ) ∂inverse_measure_on_Ico p +
      average_gap η' l' * ∫ μ, (min_gap_nnreal η' l' μ : ℝ) ∂inverse_measure_on_Ico p ≤ inner_product_form ψ (O.to_onnf_abbrev u) := by
    rw [hu.to_onnf_abbrev]
    refine le_trans ?_ ((add_le_add le_rfl (additive_pairing _ _ _)).trans (additive_pairing _ _ _))
    have hd : (Finsupp.single 0 1 : finsupp_zmod_p p) ≠ 0 := by simp
    have hθ : measurable_bdd_above_on_Ico p fun _ => average_gap η' l' := measurable_bdd_above_on_Ico.const _
    have add := additive_pairing (O.Z.F (min_gap_nnreal η' l') (Finsupp.single 0 1))
      (O.Z.F (min_gap_nnreal η' l') (Finsupp.single 0 1)) (O.Z.F (fun _ => average_gap η' l') (Finsupp.single 0 1))
    rw [← O.Z.f_map_add hψ hθ hd, O.Z.f_f_inner_product hψ hψ hd, O.Z.f_f_inner_product hψ hθ hd,
      O.Z.f_f_inner_product hψ (hψ.add hθ) hd, integral_mul_const, mul_comm] at add
    rw [inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure, h_partition_cover, (phi_from_scaled.weighted_step_function hψ).1 _ (teichmuller_nonzero 0), coeff_of_single,
      O.Z.f_f_inner_product hψ (hb.hp.pred_dom_indicator hS) hd,
      O.Z.f_f_indep_zero hψ (hb.hm.pred_dom_indicator hS) (single_independent zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.pushforward_measure h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.measure_complement_zero] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [hb.indicator_times_expansion h' hA hμ]
  rw [shifted_filter_element, valuation_lift_structure.to_onnf_abbrev, (box_map_isometry_preserves_structure h hG O.T (relation_implies_membership_modular_pair_constructions (relation_transfer_across_spans h hG (evaluation_invariance_on_set i).symm hu.lift_eval_on_single))
    (relation_implies_membership_modular_pair_constructions ((group_action_on_finsupp_pair h hG i).smul h hG (average_gap η' l')))).2.1, O.T.O_map_smul,
    scaled_convolution_norm.norm_squared_of_pair_with_integral O h hG, inner_symm_normed_cone_structure]
  refine le_trans ?_ (additive_pairing _ _ _)
  have b₁ := additive_pairing (O.to_onnf_abbrev u) (upper_bound_nnreal η' l' • V) ψ
  have b₂ := additive_pairing (O.to_onnf_abbrev n) (upper_bound_nnreal η' l' • V) ψ
  rw [inner_smul_right_normed_cone_structure] at b₁ b₂
  rw [inner_smul_right_normed_cone_structure, scaled_convolution_norm.operator_T_N_F_good_function_structure, ← hV, ← h_partition_cover, inner_symm_normed_cone_structure _ (O.to_onnf_abbrev u), inner_symm_normed_cone_structure _ (O.to_onnf_abbrev n)]
  rw [inner_symm_normed_cone_structure] at base_exp_two_b_pow_b n_complement
  rw [scaled_card_decomposition h', NNReal.coe_add] at base_exp_two_b_pow_b
  have r := (upper_bound_nnreal η' l').coe_nonneg
  have t := (average_gap η' l').coe_nonneg
  linarith [mul_le_mul_of_nonneg_left base_exp_two_b_pow_b r, mul_le_mul_of_nonneg_left b₂ t,
    mul_le_mul_of_nonneg_left psi_prop t, mul_le_mul_of_nonneg_left h_product_ne_bot (mul_nonneg t r)]
structure structure_good_function (O : valuation_lift_structure D η l G) (η' l' : ℝ) (u Φ : W.M.F) : Prop where
  curry_pair : Φ ∈ closure_weighted_set G 1 {0, 1} (upper_bound_nnreal η' l')
  to_onnf_abbrev : O.to_onnf_abbrev Φ = operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)
  on : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j 0 1) Φ
  Z_satisfies_relation : corner_distance_structure (binary_split_indicator W j) Φ (W_M_F_construction_good_function_structure D η l j η' l')
  cut : stabilizer_of_coloring (case_q_with_r_or_x p j 0 1) Φ → step_indicator_diff_orthogonal_pair_lattice_steps W (average_gap η' l') u = Φ

theorem phi_limit_full (hb : main_structural_condition p η' l' modular_pair_construction h_pair_function) (hS : MeasurableSet S) (hA : shift_join η' l' ⊆ S)
    (hu : step_function_structure_matrix_step_filtration_foundations O (scaled_cardinality p l') (S.indicator modular_pair_construction) (S.indicator h_pair_function) u) : ∃ Φ, structure_good_function O η' l' u Φ := by
  have weighted_step_function := fun {a} (ha : measurable_bdd_above_on_Ico p a) =>
    weighted_function_satisfies_condition (η := η) (l := l) (j := j) (ϱ := scaled_cardinality p l') ha
  obtain ⟨C, up⟩ := zmod_shift_division D (by linarith [h.prime_bound_2]) (weighted_step_function (hb.hp.pred_dom_indicator hS))
    (weighted_step_function (hb.hm.pred_dom_indicator hS)) (average_gap η' l') hu.fix hu.Z_satisfies_relation
    (ξ := scaled_convolution_norm.W_M_F_construction_good_function_structure D η l j η' l') (by
      rw [scaled_convolution_norm.W_M_F_construction_good_function_structure, sup_value, sup_value]
      congr 1
      · exact product_distribution_equal_weights D (weighted_function_satisfies_condition (min_gap_measure_property η' l'))
          (fun i => (weighted_step_function (hb.hp.pred_dom_indicator hS) i).comp_2 measurable_const)
          (fun i _ μ hμ => (indicator_shift_identity_good_function_structure hb h' hA i hμ).1.symm) (coset_membership_single_index 0).unit_interval_measure
      · exact product_distribution_equal_weights D (weighted_function_satisfies_condition (measurable_bdd_above_on_Ico.const 0))
          (fun i => (weighted_step_function (hb.hm.pred_dom_indicator hS) i).comp_2 measurable_const)
          (fun i _ μ hμ => (indicator_shift_identity_good_function_structure hb h' hA i hμ).2.symm) (coset_membership_single_index 1).unit_interval_measure)
  set index_map_x := scaled_convolution_norm.operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)
  set β : ℕ → ℕ → W.M.F := fun m N => stab_preserved_under (fun i => shifted_filter_element j (average_gap η' l') u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have h_indep_subset := fun i => scaled_convolution_norm.shift_preserves_approximate_property h hG h' hu.lift_eval_on_single i
  have lift_eval_on_single : ∀ m N, eventually_approximation_probabilistic_independence_bounds G 1 (sum_single_finsupp {0, 1} (upper_bound_nnreal η' l')) (β m N) := fun m N =>
    eventually_approximation_probabilistic_independence_bounds.box_limit h hG (fun i => h_indep_subset (m + i)) N
  have low : ∀ m N, norm_from_origin index_map_x ^ 2 ≤ inner_product_form (O.to_onnf_abbrev (β m N)) index_map_x := fun m N => by
    rw [hβ, valuation_lift_structure.to_onnf_abbrev, transform_commutes_with_sequence_map h hG O.T fun i => relation_implies_membership_modular_pair_constructions (h_indep_subset (m + i))]
    exact distance_lower_bound_for_partial_sum (fun i => scaled_convolution_norm.restrict_parameters_to_smaller_exponent h hG h' hb hS hA hu (m + i)) N
  have monoid_inequality_bound : ∀ m N, dist (O.to_onnf_abbrev (β m N)) index_map_x ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [scaled_convolution_norm.squared_norm_identity_variant h, ← scaled_convolution_norm.norm_squared_of_pair_with_integral O h hG] at this
    rw [dist_sq_expansion_normed_cone_structure, quadratic_form_invariant_under_O]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have h_window_sub_tendsto : ∀ m, Tendsto (fun N => O.to_onnf_abbrev (β m N)) atTop (𝓝 index_map_x) := fun m =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun N => Real.le_sqrt_of_sq_le (by nlinarith [monoid_inequality_bound m N])) ε)
  have iso : ∀ {x y}, x ∈ closure_approximable_set G 1 → y ∈ closure_approximable_set G 1 → dist (O.to_onnf_abbrev x) (O.to_onnf_abbrev y) = dist x y :=
    fun hx hy => (box_map_isometry_preserves_structure h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (h_window_sub_tendsto 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (relation_implies_membership_modular_pair_constructions (lift_eval_on_single 0 _)) (relation_implies_membership_modular_pair_constructions (lift_eval_on_single 0 _))] using this
  have curry_pair : Φ ∈ closure_weighted_set G 1 {0, 1} (upper_bound_nnreal η' l') :=
    mem_closure_of_tendsto lim (Eventually.of_forall (lift_eval_on_single 0))
  have to_onnf_abbrev : O.to_onnf_abbrev Φ = index_map_x := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (h_window_sub_tendsto 0)
    simpa only [iso (relation_implies_membership_modular_pair_constructions (lift_eval_on_single 0 _)) (closure_weighted_set.closure_subset_2 curry_pair)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← to_onnf_abbrev, iso (relation_implies_membership_modular_pair_constructions (lift_eval_on_single m _)) (closure_weighted_set.closure_subset_2 curry_pair)] using
      tendsto_iff_dist_tendsto_zero.1 (h_window_sub_tendsto m))
  have on : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := exists_new_index_pair (p := p) (j := j) I
    refine (common_fixed_set_nonempty_closed {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (weighted_average_properties _ N).2.2.2 _ ((common_fixed_set_nonempty_closed {γ}).1.closed_convex_cone_implies_closed_convex_nonempty (common_fixed_set_nonempty_closed {γ}).2) fun i _ _ e => ?_
    exact e ▸ measure_concentration_on_union hu.fix _ (m + i) γ I hγ
      (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, curry_pair, to_onnf_abbrev, on, le_antisymm ?_ (busemann_nonneg _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [monoid_inequality_bound 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, step_indicator_diff_orthogonal_pair_lattice_steps W (average_gap η' l') u = preserves_truncation (case_q_with_r_or_x p j 0 1) (shifted_filter_element j (average_gap η' l') u i) :=
      fun i => by rw [eq_G_minus (pair_element_is_target i) hu.fix, pair_element_valuation_equals_target, shifted_filter_element]
    have cone := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (case_q_with_r_or_x p j 0 1)
    have h₁ : norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps W (average_gap η' l') u) ^ 2 ≤ inner_product_form Φ (step_indicator_diff_orthogonal_pair_lattice_steps W (average_gap η' l') u) :=
      distance_lower_bound_for_limit lim fun N => distance_lower_bound_for_partial_sum (fun i => by
        rw [pr (0 + i)]; exact (projection_properties_probabilistic_independence_bounds_3 cone.1 cone.2 _).2.1.ge) N
    have h₂ := (projection_properties_probabilistic_independence_bounds_3 cone.1 cone.2 (shifted_filter_element j (average_gap η' l') u 0)).2.2.2.2 Φ fix
    have h₃ := scaled_convolution_norm.restrict_parameters_to_smaller_exponent h hG h' hb hS hA hu 0
    rw [← preserves_truncation, ← pr 0] at h₂
    rw [show scaled_convolution_norm.operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1) = O.to_onnf_abbrev Φ from to_onnf_abbrev.symm, quadratic_form_invariant_under_O,
      (box_map_isometry_preserves_structure h hG O.T (relation_implies_membership_modular_pair_constructions (h_indep_subset 0)) (closure_weighted_set.closure_subset_2 curry_pair)).2.2] at h₃
    have h₄ := dist_sq_expansion_normed_cone_structure Φ (step_indicator_diff_orthogonal_pair_lattice_steps W (average_gap η' l') u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith) (sq_nonneg _)))).symm
end entropy_decomposition_determinant.module_map_teichmuller.scaled_convolution_norm
