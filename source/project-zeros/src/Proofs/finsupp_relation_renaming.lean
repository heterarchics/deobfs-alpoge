module

public import Proofs.isometry_modular_constructions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l : ℝ} {D : dense_data_structure W} {G : modular_function_space W j}

section admissible_data_probabilistic_independence_bounds
variable {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {B : admissible_data_probabilistic_independence_bounds p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : finsupp_zmod_p p}
theorem lapply_is_additive (i : ℕ) : is_nonzero_vanishing_eventually p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, (eventually_ne_atTop i).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun h (Finsupp.single i 1)
  · simp [e, Finsupp.single_apply, hn.symm]
theorem F_gamma_d_H_lapply_relation (hγ : measurable_bdd_above_on_Ico p γ) (hy : B.is_orthogonal_to_span y) {i : ℕ} (hd : d i ≠ 0) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  ((B.top_relation hγ (lapply_is_additive i) hd).step_partition_characterization y).1 ((hy.weighted_step_function hγ).2.2 d _ (lapply_is_additive i) hd)
theorem F_gamma_d_commute_add (hγ : measurable_bdd_above_on_Ico p γ) (hy : B.is_orthogonal_to_span y) (hy' : B.is_orthogonal_to_span y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h0
    exact hd (Finsupp.ext h0)
  have o := B.top_relation hγ (lapply_is_additive i) hi
  rw [op_commutativity _ y', ← normed_smul_metric_space.valid_params_probabilistic_independence_bounds.associativity_x o (F_gamma_d_H_lapply_relation hγ hy' hi) (F_gamma_d_H_lapply_relation hγ hy hi),
    op_commutativity y' y]
theorem F_gamma_d_dprime_add_distrib (hγ : measurable_bdd_above_on_Ico p γ) (hy : B.is_orthogonal_to_span y) (hy' : B.is_orthogonal_to_span y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have h_d_ne_zero : d' ≠ 0 := by simpa using ind.ne_zero 1
  have o := B.top_relation hγ (lapply_is_additive i) hd
  have q : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, inner_symm_normed_cone_structure, B.f_f_indep_zero hγ hγ ind,
      B.f_h_vanishing_zero hγ hγ (lapply_is_additive i) h_d_ne_zero (by simpa using hd'), add_zero]
  have hz := normed_smul_metric_space.valid_params_probabilistic_independence_bounds.box o (F_gamma_d_H_lapply_relation hγ hy' hd) q
  have h_eval_pair := normed_smul_metric_space.valid_params_probabilistic_independence_bounds.box o (F_gamma_d_H_lapply_relation hγ hy' hd) (F_gamma_d_H_lapply_relation hγ hy hd)
  rw [op_commutativity (y ⊞₂ B.F γ d), ← normed_smul_metric_space.valid_params_probabilistic_independence_bounds.associativity_x o hz (F_gamma_d_H_lapply_relation hγ hy hd),
    F_gamma_d_commute_add hγ hy' hy h_d_ne_zero, normed_smul_metric_space.valid_params_probabilistic_independence_bounds.associativity_x o h_eval_pair q, op_commutativity y' y, op_commutativity (B.F γ d')]
end admissible_data_probabilistic_independence_bounds

private theorem equiv_outside_finset_iff {I : Finset pair_index_type_entropy_decomposition_determinant} {a b : product_finite_type} : sqrt_2 I a b ↔ ∀ n ∉ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩
private theorem equiv_inside_finset_iff {I : Finset pair_index_type_entropy_decomposition_determinant} {a b : product_finite_type} : rescaled_eta I a b ↔ ∀ n ∈ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem renaming_union_right {γ : equiv_relabeling_as_monodromy_matrix} {J : Finset pair_index_type_entropy_decomposition_determinant} (hγ : Renaming γ.1 J) (I : Finset pair_index_type_entropy_decomposition_determinant) :
    Renaming γ.1 (J ∪ I) := by
  refine ⟨fun ω => equiv_outside_finset_iff.2 fun n hn =>
    equiv_outside_finset_iff.1 (hγ.1 ω) n fun h => hn (Finset.mem_union_left _ h),
    fun ω ω' e => equiv_inside_finset_iff.2 fun n hn => ?_⟩
  by_cases left_kernel_of_one_minus_eps : n ∈ J
  · exact equiv_inside_finset_iff.1 (hγ.2 ω ω' (equiv_inside_finset_iff.2 fun m hm =>
      equiv_inside_finset_iff.1 e m (Finset.mem_union_left _ hm))) n left_kernel_of_one_minus_eps
  · rw [equiv_outside_finset_iff.1 (hγ.1 ω) n left_kernel_of_one_minus_eps, equiv_outside_finset_iff.1 (hγ.1 ω') n left_kernel_of_one_minus_eps]
    exact equiv_inside_finset_iff.1 e n hn

omit [Fact p.Prime] in
theorem renaming_preserves_relation_disjoint {γ : equiv_relabeling_as_monodromy_matrix} {I J : Finset pair_index_type_entropy_decomposition_determinant} (hγ : Renaming γ.1 I) (hd : Disjoint J I)
    {a b : product_finite_type}
    (h : sqrt_2 J a b) : sqrt_2 J (γ.1 a) (γ.1 b) := by
  rw [equiv_outside_finset_iff] at h ⊢
  intro n hn
  by_cases hI : n ∈ I
  · have hf : rescaled_eta I a b := equiv_inside_finset_iff.2 fun m hm => h m (Finset.disjoint_right.1 hd hm)
    exact equiv_inside_finset_iff.1 (hγ.2 a b hf) n hI
  · rw [equiv_outside_finset_iff.1 (hγ.1 a) n hI, equiv_outside_finset_iff.1 (hγ.1 b) n hI]
    exact h n hn
private theorem eval_additive_modular_pair_constructions (a b : finsupp_zmod_p_pow p j) : lift_to_zmod_p_pow (a + b) = fun ω => lift_to_zmod_p_pow a ω + lift_to_zmod_p_pow b ω := binary_form_additive even_embedding a b
private theorem product_index_shift_identity (i : ℕ) : no_bad_pair_up_to_r (transvection_even_odd_pair p j i * double_swap_composite p j i) 0 = single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2) ∧
    no_bad_pair_up_to_r (transvection_even_odd_pair p j i * double_swap_composite p j i) 1 = single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3) ∧
    no_bad_pair_up_to_r (transvection_even_odd_pair p j i * double_swap_composite p j i) (2 * i + 2) = single_finsupp_probabilistic_independence_bounds 0 ∧ no_bad_pair_up_to_r (transvection_even_odd_pair p j i * double_swap_composite p j i) (2 * i + 3) = single_finsupp_probabilistic_independence_bounds 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → no_bad_pair_up_to_r (transvection_even_odd_pair p j i * double_swap_composite p j i) l = single_finsupp_probabilistic_independence_bounds l := by
  rw [composition_action_on_element, composition_action_on_element, composition_action_on_element, composition_action_on_element, (eval_double_swap_swaps_four_indices i).1, (eval_double_swap_swaps_four_indices i).2.1, (eval_double_swap_swaps_four_indices i).2.2.1,
    (eval_double_swap_swaps_four_indices i).2.2.2.1]
  exact ⟨(eval_swap_adds_at_two_indices i).1, (eval_swap_adds_at_two_indices i).2.1, (eval_swap_adds_at_two_indices i).2.2 0 (by omega) (by omega),
    (eval_swap_adds_at_two_indices i).2.2 1 (by omega) (by omega), fun l a b c d => by
      rw [composition_action_on_element, (eval_double_swap_swaps_four_indices i).2.2.2.2 l a b c d]
      exact (eval_swap_adds_at_two_indices i).2.2 l c d⟩
variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {u Φ : W.M.F}
omit h hG in
theorem structure_good_function.apply_satisfies (hΦ : structure_good_function O u Φ) : is_nonpositive_on_special_set Φ := by
  obtain ⟨Ξ, h_dense_subspace, R⟩ := dense_subfield_exists W j 2
  have zero : measurable_bdd_above_on_Ico p 0 := measurable_bdd_above_on_Ico.const 0
  have n₀ := weight_family_is_admissible (D := D) (j := j + 1)
    (weighted_function_satisfies_condition (η := η) (l := l) (j := j) (ϱ := upper_bound_nnreal η l) (min_gap_measure_property η l))
  have n₁ := weight_family_is_admissible (D := D) (j := j + 1)
    (weighted_function_satisfies_condition (η := η) (l := l) (j := j) (ϱ := upper_bound_nnreal η l) zero)
  have u₀ := (coset_membership_single_index (p := p) (j := j) 0).unit_interval_measure
  have u₁ := (coset_membership_single_index (p := p) (j := j) 1).unit_interval_measure
  have on : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j 0 1) (W_M_F_construction_good_function_structure D η l j) :=
    (indexed_fixed_set_nonempty_closed _).1.box _ (((coset_membership_single_index 0).indep_implies_determined (n₀.eqv.span_implies u₀)).mono Finset.subset_union_left) _
      (((coset_membership_single_index 1).indep_implies_determined (n₁.eqv.span_implies u₁)).mono Finset.subset_union_right)
  have Z_satisfies_relation : corner_distance_structure Ξ Φ (W_M_F_construction_good_function_structure D η l j) := by
    rw [corner_distance_structure, R.two 0 (by norm_num) 1 (by norm_num) zero_ne_one Φ _ hΦ.on on]
    exact hΦ.Z_satisfies_relation
  have phi_from_scaled : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (W_M_F_construction_good_function_structure D η l j) :=
    (relation_set_nonempty R.top_relation).box _
      (R.coprimality_of_weighted_element D (weighted_function_satisfies_condition (min_gap_measure_property η l)) (a := 0) (by norm_num)) _
      (R.coprimality_of_weighted_element D (weighted_function_satisfies_condition zero) (a := 1) (by norm_num))
  have := corner_distance_structure.apply_satisfies R.top_relation phi_from_scaled Z_satisfies_relation (convolution_of_equidistributed_pair n₀ n₁ (distinct_cosets_dependence_pair zero_ne_one).unit_interval_measure) R.inv 0
  simpa using this
include h hG
theorem g_prime_commutes_with_embedding (g : transfer_structure_congruence p j) {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) :
    O.T.b.to_module_map g (O.G' a) = O.G' (g.1 a) := by
  rw [valuation_lift_structure.G', valuation_lift_structure.G', valuation_lift_structure.to_onnf_abbrev, valuation_lift_structure.to_onnf_abbrev, O.T.group_action_commutes_with_limit, scalar_action_homomorphism_evaluation,
    (group_up_property h hG).eqv.equiv_action_on_titchmuller g ha]
theorem structure_good_function.move (hΦ : structure_good_function O u Φ) (g : transfer_structure_congruence p j) : density_x _ even_embedding g • Φ ∈ closure_weighted_set G g {0, 1} (upper_bound_nnreal η l) ∧
    O.to_onnf_abbrev (density_x _ even_embedding g • Φ) = operator_T_N_F_good_function_structure O (no_bad_pair_up_to_r g 0) (no_bad_pair_up_to_r g 1) ∧ (mk_pair_element g 0 1).is_pull_family (density_x _ even_embedding g • Φ) := by
  refine ⟨by simpa using closure_weighted_set.move h hG hΦ.curry_pair g, ?_, ?_⟩
  · have hb : ∀ x y, O.T.b.to_module_map g (x ⊞₂ y) = O.T.b.to_module_map g x ⊞₂ O.T.b.to_module_map g y := fun x y => by
      simp only [group_action_on_matroid.to_module_map, map_preserves_addition_matroid_filtration_valuation]
    have hs : ∀ (c : ℝ≥0) x, O.T.b.to_module_map g (c • x) = c • O.T.b.to_module_map g x := fun c x => by
      simp only [group_action_on_matroid.to_module_map, map_preserves_smul]
    simp only [valuation_lift_structure.to_onnf_abbrev]
    rw [← scalar_action_homomorphism_evaluation, ← O.T.group_action_commutes_with_limit, ← valuation_lift_structure.to_onnf_abbrev, hΦ.to_onnf_abbrev, operator_T_N_F_good_function_structure, operator_T_N_F_good_function_structure, hb, hs, hb,
      g_prime_commutes_with_embedding h hG g (teichmuller_nonzero 0), g_prime_commutes_with_embedding h hG g (teichmuller_nonzero 1),
      O.morphism_act_step_compat h hG (min_gap_measure_property η l) g (teichmuller_nonzero 0)]
  · simp only [partition_block.is_pull_family, mk_pair_element, inv_smul_smul]
    exact hΦ.on
theorem up_image_in_range (O : valuation_lift_structure D η l G) (g : transfer_structure_congruence p j) (a : ℕ) :
    G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g a)) ∈ closure_approximable_set G g :=
  relation_implies_membership_modular_pair_constructions (valuation_lift_structure.G_up_lift h hG g a)
theorem box_product_lift_identity (g : transfer_structure_congruence p j) (a b c d : ℕ) :
    (O.G' (no_bad_pair_up_to_r g a) ⊞₂ O.G' (no_bad_pair_up_to_r g b)) ⊞₂ (O.G' (no_bad_pair_up_to_r g c) ⊞₂ O.G' (no_bad_pair_up_to_r g d)) =
    O.to_onnf_abbrev ((G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g a)) ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g b))) ⊞₂
      (G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g c)) ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g d)))) := by
  have m := up_image_in_range h hG O g
  have k := (box_is_closed_and_compact h hG g).1
  simp only [valuation_lift_structure.G', valuation_lift_structure.to_onnf_abbrev]
  rw [(box_map_isometry_preserves_structure h hG O.T (k.box _ (m a) _ (m b)) (k.box _ (m c) _ (m d))).2.1,
    (box_map_isometry_preserves_structure h hG O.T (m a) (m b)).2.1, (box_map_isometry_preserves_structure h hG O.T (m c) (m d)).2.1]
private theorem exists_containing_set (g : transfer_structure_congruence p j) (s : Finset ℕ) :
    ∃ K : Set W.M.F, convex_hull_like_set K ∧ ∀ l ∈ s, G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g l)) ∈ K := by
  obtain ⟨K, f, m, -⟩ := exists_normed_set_containing_family (conditional_lift_independence.independence_of_family_from_finset g s)
    (x := fun i : s => G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i))) fun i =>
      ⟨(group_up_property h hG).apply_satisfies _ (digit_extraction_teichmuller_units.teichmuller_lift_component_is_unit g i), (group_up_property h hG).eqv.span_implies (digit_extraction_teichmuller_units.teichmuller_lift_component_is_unit g i)⟩
  exact ⟨K, f, fun l hl => m ⟨l, hl⟩⟩
theorem box_product_shift_identity (i : ℕ) :
    operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2)) (single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3)) ⊞₂
      operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds (2 * i + 2)) (single_finsupp_probabilistic_independence_bounds (2 * i + 3)) =
      operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1) ⊞₂ operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds (2 * i + 2)) (single_finsupp_probabilistic_independence_bounds (2 * i + 3)) := by
  have hψ := min_gap_measure_property (p := p) η l
  have b₂ : no_bad_pair_up_to_r (transvection_zero_one_pair p j i) (2 * i + 2) = single_finsupp_probabilistic_independence_bounds (2 * i + 2) := (eval_shift_adds_at_zero_one i).2.2 _ (by omega) (by omega)
  have b₃ : no_bad_pair_up_to_r (transvection_zero_one_pair p j i) (2 * i + 3) = single_finsupp_probabilistic_independence_bounds (2 * i + 3) := (eval_shift_adds_at_zero_one i).2.2 _ (by omega) (by omega)
  have eventually_relation_at_top : ∀ {a b : finsupp_zmod_p_pow p j}, reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0 → reduce_mod_p_probabilistic_independence_bounds_3 b ≠ 0 → O.Z.is_orthogonal_to_span (upper_bound_nnreal η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.orthogonal_set_is_nonempty.cone.smul _ _ (commutator_in_subgroup O h hG ha hb)
  have k₂ := eventually_relation_at_top (teichmuller_nonzero (2 * i + 2)) (teichmuller_nonzero (2 * i + 3))
  have h_linear_indep_2 : LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p j), reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds (2 * i + 2) : finsupp_zmod_p_pow p j)] :=
    independence_of_family_from_finset 1 (show 0 ≠ 2 * i + 2 by omega)
  have li : LinearIndependent (ZMod p)
      ![reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2) : finsupp_zmod_p_pow p j), reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds (2 * i + 2) : finsupp_zmod_p_pow p j)] := by
    simpa only [(eval_shift_adds_at_zero_one i).1, b₂] using independence_of_family_from_finset (transvection_zero_one_pair p j i) (show 0 ≠ 2 * i + 2 by omega)
  have hB : reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3) : finsupp_zmod_p_pow p j) ≠ 0 := (eval_shift_adds_at_zero_one i).2.1 ▸ endo_coeff_nonzero (transvection_zero_one_pair p j i) 1
  obtain ⟨K, f, m⟩ := exists_containing_set h hG (transvection_zero_one_pair p j i) {0, 1, 2 * i + 2, 2 * i + 3}
  obtain ⟨K₀, f₀, m₀⟩ := exists_containing_set h hG 1 {0, 1, 2 * i + 2, 2 * i + 3}
  have le := (hG.G_up_properties h j.le_succ).2.1
  have e₁ := box_product_lift_identity h hG (O := O) (transvection_zero_one_pair p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have e₀ := box_product_lift_identity h hG (O := O) 1 0 1 (2 * i + 2) (2 * i + 3)
  rw [convex_hull_like_set.commutative_pair_swap f (m 0 (by simp)) (m 1 (by simp)) (m (2 * i + 2) (by simp))
      (m (2 * i + 3) (by simp)),
    (eval_shift_adds_at_zero_one i).1, (eval_shift_adds_at_zero_one i).2.1, b₂, b₃, eval_additive_modular_pair_constructions, eval_additive_modular_pair_constructions,
    le _ _ (distinct_cosets_dependence_pair (p := p) (j := j) (a := 0) (b := 2 * i + 2) (by omega)).unit_interval_measure,
    le _ _ (distinct_cosets_dependence_pair (p := p) (j := j) (a := 1) (b := 2 * i + 3) (by omega)).unit_interval_measure] at e₁
  rw [convex_hull_like_set.commutative_pair_swap f₀ (m₀ 0 (by simp)) (m₀ 1 (by simp)) (m₀ (2 * i + 2) (by simp))
    (m₀ (2 * i + 3) (by simp))] at e₀
  simp only [operator_T_N_F_good_function_structure]
  rw [F_gamma_d_dprime_add_distrib hψ (eventually_relation_at_top (by simpa using li.ne_zero 0) hB) k₂ li (i := 0)
      (by simp [coeff_map_additive, coeff_of_single])
      (by simp [coeff_of_single, Finsupp.single_apply]),
    F_gamma_d_dprime_add_distrib hψ (eventually_relation_at_top (teichmuller_nonzero 0) (teichmuller_nonzero 1)) k₂ h_linear_indep_2 (i := 0) (by simp [coeff_of_single])
      (by simp [coeff_of_single, Finsupp.single_apply]),
    coeff_map_additive, O.Z.f_add_indep_swap hψ h_linear_indep_2, ← smul_dist_add, ← smul_dist_add, e₁.trans e₀.symm]
  rfl
theorem structure_good_function.flat (hΦ : structure_good_function O u Φ) (i : ℕ) :
    density_x _ even_embedding (transvection_even_odd_pair p j i * double_swap_composite p j i) • Φ ⊞₂ density_x _ even_embedding (double_swap_composite p j i) • Φ =
    Φ ⊞₂ density_x _ even_embedding (double_swap_composite p j i) • Φ := by
  have f := product_index_shift_identity (p := p) (j := j) i
  have b₂ : no_bad_pair_up_to_r (transvection_zero_one_pair p j i) (2 * i + 2) = single_finsupp_probabilistic_independence_bounds (2 * i + 2) := (eval_shift_adds_at_zero_one i).2.2 _ (by omega) (by omega)
  have b₃ : no_bad_pair_up_to_r (transvection_zero_one_pair p j i) (2 * i + 3) = single_finsupp_probabilistic_independence_bounds (2 * i + 3) := (eval_shift_adds_at_zero_one i).2.2 _ (by omega) (by omega)
  have A_j_le_F := hΦ.move h hG (transvection_even_odd_pair p j i * double_swap_composite p j i)
  have floor_scaled_decay := hΦ.move h hG (double_swap_composite p j i)
  rw [f.1, f.2.1] at A_j_le_F
  rw [(eval_double_swap_swaps_four_indices i).1, (eval_double_swap_swaps_four_indices i).2.1] at floor_scaled_decay
  have hd : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    omega
  have xA :=
    closure_weighted_set.q0_pow_2b_minus_1 h hG (span_pair_independent_of_indices (f.1.trans (eval_shift_adds_at_zero_one i).1.symm) (f.2.1.trans (eval_shift_adds_at_zero_one i).2.1.symm)) A_j_le_F.1
  have xC := closure_weighted_set.q0_pow_2b_minus_1 h hG (span_pair_independent_of_indices ((eval_double_swap_swaps_four_indices i).1.trans b₂.symm) ((eval_double_swap_swaps_four_indices i).2.1.trans b₃.symm)) floor_scaled_decay.1
  have h_subspace_family := closure_weighted_set.q0_pow_2b_minus_1 h hG (g' := 1) (span_pair_independent_of_indices (eval_double_swap_swaps_four_indices i).1 (eval_double_swap_swaps_four_indices i).2.1) floor_scaled_decay.1
  have s₄ : multiplicative_submultiplicative 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) =
      multiplicative_submultiplicative (transvection_zero_one_pair p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have m := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => mem_supported_iff_support_subset (transvection_zero_one_pair p j i) hl
    have m₁ := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
      mem_supported_iff_support_subset (1 : transfer_structure_congruence p j) hl
    refine span_mutual_containment_equality (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | (rfl | rfl)
    · have := sub_mem (m 0 (by simp)) (m (2 * i + 2) (by simp))
      rwa [(eval_shift_adds_at_zero_one i).1, b₂, add_sub_cancel_right] at this
    · have := sub_mem (m 1 (by simp)) (m (2 * i + 3) (by simp))
      rwa [(eval_shift_adds_at_zero_one i).2.1, b₃, add_sub_cancel_right] at this
    · exact (show single_finsupp_probabilistic_independence_bounds (2 * i + 2) ∈ _ from b₂ ▸ m (2 * i + 2) (by simp))
    · exact (show single_finsupp_probabilistic_independence_bounds (2 * i + 3) ∈ _ from b₃ ▸ m (2 * i + 3) (by simp))
    · rw [(eval_shift_adds_at_zero_one i).1]
      exact add_mem (m₁ 0 (by simp)) (m₁ (2 * i + 2) (by simp))
    · rw [(eval_shift_adds_at_zero_one i).2.1]
      exact add_mem (m₁ 1 (by simp)) (m₁ (2 * i + 3) (by simp))
    · rw [b₂]
      exact m₁ _ (by simp)
    · rw [b₃]
      exact m₁ _ (by simp)
  apply dist_eq_zero.1
  rw [← (box_map_isometry_preserves_structure h hG O.T (closure_weighted_set.closure_subset_2 (closure_weighted_set.box h hG hd xA xC))
      (closure_weighted_set.closure_subset_2 (closure_weighted_set.q0_pow_2b_minus_1 h hG s₄ (closure_weighted_set.box h hG hd hΦ.curry_pair h_subspace_family)))).1,
    (box_map_isometry_preserves_structure h hG O.T (closure_weighted_set.closure_subset_2 xA) (closure_weighted_set.closure_subset_2 xC)).2.1,
    (box_map_isometry_preserves_structure h hG O.T (closure_weighted_set.closure_subset_2 hΦ.curry_pair) (closure_weighted_set.closure_subset_2 h_subspace_family)).2.1,
    show O.T.to_onnf_abbrev.to_module_map _ = _ from A_j_le_F.2.1, show O.T.to_onnf_abbrev.to_module_map _ = _ from floor_scaled_decay.2.1,
    show O.T.to_onnf_abbrev.to_module_map _ = _ from hΦ.to_onnf_abbrev,
    box_product_shift_identity h hG i,
    dist_self]

omit h hG in
private theorem eval_commutes_with_renaming_outside_support {γ : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (hγ : Renaming γ.1 I) {l : ℕ}
    (hl : pair_index_with_even_embedding p j l ∉ I)
    (ω : product_finite_type) : lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p j) (γ.1 ω) = lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds l) ω := by
  have := (eval_eq_iff_pointwise_eq (zmod_card_ge_two p j) (even_embedding l) (γ.1 ω) ω).2 (equiv_outside_finset_iff.1 (hγ.1 ω) _ hl)
  rw [← evaluation_formula_modular_pair_constructions] at this
  exact this
theorem structure_good_function.span_implies (hΦ : structure_good_function O u Φ) : stabilizer_of_coloring (case_q_with_r_or_x p j 0 1) Φ := by
  intro γ hγ
  have boolean_component_weight : ∀ ω, case_q_with_r_or_x p j 0 1 (γ.1 ω) = case_q_with_r_or_x p j 0 1 ω := fun ω => by
    simpa using (congrFun hγ (γ.1 ω)).symm
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := γ.2
  obtain ⟨m, hm⟩ := exists_new_index_pair (p := p) (j := j) (J ∪ pair_index_finset p j 0 1)
  have h_applied := hm m le_rfl
  have tail_span := Finset.disjoint_union_right.1 h_applied
  have f := product_index_shift_identity (p := p) (j := j) m
  have mem₂ : pair_index_with_even_embedding p j (2 * m + 2) ∈ pair_index_finset p j (2 * m + 2) (2 * m + 3) := by simp [pair_index_finset]
  have h_mem_pair_index : pair_index_with_even_embedding p j (2 * m + 3) ∈ pair_index_finset p j (2 * m + 2) (2 * m + 3) := by simp [pair_index_finset]
  have h_fixed_point_6 : ∀ (δ : equiv_relabeling_as_monodromy_matrix) (I : Finset pair_index_type_entropy_decomposition_determinant), Renaming δ.1 I →
      Disjoint (pair_index_finset p j (2 * m + 2) (2 * m + 3)) I →
      ∀ (g : transfer_structure_congruence p j) {y : W.M.F}, (mk_pair_element g 0 1).is_pull_family y →
      (mk_pair_element g 0 1).block_to_move_alt = sqrt_2 (pair_index_finset p j (2 * m + 2) (2 * m + 3)) →
      (∀ ω, lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0) (δ.1 ω) = lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0) ω) → (∀ ω, lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1) (δ.1 ω) = lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1) ω) →
      δ • y = y := by
    intro δ I hδ hd g y hy hc e₀ e₁
    refine group_action_fixed_point_modular_pair_constructions hy (fun ω => ?_) (fun a b hab => ?_)
    · have e := pair_element_is_join_of_evals g (zero_ne_one (α := ℕ))
      rw [partition_block.Is] at e
      rw [← e]
      show shifted_pair (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)) (δ.1 ω) = shifted_pair (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)) ω
      simp only [shifted_pair, e₀, e₁]
    · rw [hc] at hab ⊢
      exact renaming_preserves_relation_disjoint hδ hd hab
  have w₂ := eval_commutes_with_renaming_outside_support left_kernel_of_one_minus_eps (fun h => Finset.disjoint_left.1 tail_span.1 mem₂ h)
  have w₃ := eval_commutes_with_renaming_outside_support left_kernel_of_one_minus_eps (fun h => Finset.disjoint_left.1 tail_span.1 h_mem_pair_index h)
  have adjoin_fixed_by_automorphism : γ • density_x _ even_embedding (transvection_even_odd_pair p j m * double_swap_composite p j m) • Φ = density_x _ even_embedding (transvection_even_odd_pair p j m * double_swap_composite p j m) • Φ :=
    h_fixed_point_6 γ J left_kernel_of_one_minus_eps tail_span.1 _ (hΦ.move h hG _).2.2
      (pair_element_equals_construction ⟨by omega, by omega⟩ f.2.2.1 f.2.2.2.1 f.2.2.2.2)
      (fun ω => by
        rw [f.1, eval_additive_modular_pair_constructions]
        exact congrArg₂ (· + ·) (congrArg Prod.fst (boolean_component_weight ω)) (w₂ ω))
      (fun ω => by
        rw [f.2.1, eval_additive_modular_pair_constructions]
        exact congrArg₂ (· + ·) (congrArg Prod.snd (boolean_component_weight ω)) (w₃ ω))
  have swap_preserves_span := pair_element_equals_construction (g := double_swap_composite p j m) ⟨by omega, by omega⟩ (eval_double_swap_swaps_four_indices m).2.2.1 (eval_double_swap_swaps_four_indices m).2.2.2.1
    (eval_double_swap_swaps_four_indices m).2.2.2.2
  have h_empty_support : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j (2 * m + 2) (2 * m + 3)) (density_x _ even_embedding (double_swap_composite p j m) • Φ) :=
    fun δ I hδ hd =>
    h_fixed_point_6 δ I hδ hd _ (hΦ.move h hG _).2.2 swap_preserves_span
      (fun ω => by
        rw [(eval_double_swap_swaps_four_indices m).1]
        exact eval_commutes_with_renaming_outside_support hδ (fun h => Finset.disjoint_left.1 hd mem₂ h) ω)
      (fun ω => by
        rw [(eval_double_swap_swaps_four_indices m).2.1]
        exact eval_commutes_with_renaming_outside_support hδ (fun h => Finset.disjoint_left.1 hd h_mem_pair_index h) ω)
  have fixes_extends_to_complex : γ • density_x _ even_embedding (double_swap_composite p j m) • Φ = density_x _ even_embedding (double_swap_composite p j m) • Φ :=
    h_empty_support γ J left_kernel_of_one_minus_eps tail_span.1
  have fl := hΦ.flat h hG m
  have e : γ • Φ ⊞₂ density_x _ even_embedding (double_swap_composite p j m) • Φ = Φ ⊞₂ density_x _ even_embedding (double_swap_composite p j m) • Φ := by
    have := congrArg (γ • ·) fl
    simp only [smul_add_distributive, adjoin_fixed_by_automorphism, fixes_extends_to_complex] at this
    rw [← this, fl]
  have steps_in_complement : all_steps_in_complement_family W (pair_index_finset p j (2 * m + 2) (2 * m + 3)) (γ • Φ) :=
    ((hΦ.on.mono (Finset.subset_union_right (s₁ := J))).renaming (renaming_union_right left_kernel_of_one_minus_eps _)).sqrt_2 h_applied
  have := (dist_add_complement_eq (B := partition_block.identity_basis _) ((structure_good_function.apply_satisfies hΦ).g _) (membership_iff_modular_pair_constructions.2 h_empty_support) (second_membership_iff.2 steps_in_complement)
    (second_membership_iff.2 (hΦ.on.sqrt_2 tail_span.2))).1
  rw [op_commutativity _ (γ • Φ), op_commutativity _ Φ, e, dist_self] at this
  exact dist_eq_zero.1 this.symm
end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
