module

public import Proofs.equidistribution_finsupp_span

import Proofs.sum_shift_nilpotent_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (is_pull_family)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence (sum_map_translation_linearity sum_map_congruence weighted_sum_add_scalar)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.fiber_data_structure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.fiber_data_structure (shift_rearrangement)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.fiber_data_structure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (transitive_via)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (conjugate_tau le_constant_map isometry_commutes_with_partial_sum)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {g g' : transfer_structure_congruence p j} {d : ℕ} {β β' : ℕ →₀ ℝ}
    {u u' : W.M.F}

theorem characterization_of_special_element : invariant_module_element d g β u ↔ independent_of_shifted p j u ∧
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds (gamma_condition W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d))) (indexed_module_construction W (character_set_range (p ^ (j + 1)) even_embedding d)) u ∧
    ∀ σ, splitting_condition_character_orthogonality_independence (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ mf_from_embedding_finsupp W odd_embedding g β) = u ⊞₂ mf_from_embedding_finsupp
        W odd_embedding g β := by
  have hFE : (partition_block.image_finset_under_embedding_dense_module_evaluation (character_set_range (p ^ (j + 1)) even_embedding d)).top W = gamma_condition W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d)) := by
    rw [partition_block.top_eq_g_smul]; exact one_smul _ _
  unfold invariant_module_element
  rw [hFE, (pairing_holds _).witness_equivalence_under_condition]
  simp only [iff_splitting_condition]

theorem existence_of_separating_index_set {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, independent_of_shifted p j (z i)) :
    ∃ I, (∀ i ∈ s, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (z i)) ∧ ∀ l, trace_JAJA (p ^ (j + 1)) (odd_embedding l) ∉ I := by
  classical
  choose! I hI hO using h
  refine ⟨s.biUnion I, fun i hi => (hI i hi).mono (Finset.subset_biUnion_of_mem I hi),
      fun l hl => ?_⟩
  obtain ⟨i, hi, hl⟩ := Finset.mem_biUnion.1 hl
  exact hO i hi l hl

omit [Fact p.Prime] in
theorem eventual_coprime_and_support_condition (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d ∧ β.support ⊆ Finset.range d := by
  refine (eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g).and ((eventually_ge_atTop (β.support.sup id + 1)).mono ?_)
  intro d hd l hl
  exact Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) hl) (Nat.lt_of_succ_le hd))

private theorem exclusion_from_generated_set (q d l : ℕ) : trace_JAJA q (even_embedding l) ∉ character_set_range q odd_embedding d := fun hl => by
  obtain ⟨l', -, e⟩ := mem_iff_exists_lt.1 hl
  exact ne_character_orthogonality_independence_3 l l' (injective_character_orthogonality_independence_3.1 e).symm

theorem multiplicative_transfer_of_special_property (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (hβ : β.support ⊆ Finset.range d) (hg' : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g' d)
    (hu : invariant_module_element d g β u) :
    invariant_module_element d (g' * g) β (t_pow_r_eq _ even_embedding g' • u) := by
  have pm_identity := prime_at_least_two p j
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := characterization_of_special_element.1 hu
  have submonoid_element_is_nonsingular := renaming_hom_preserves_renaming even_embedding pm_identity hg'
  have h_group_action_fixes : t_pow_r_eq (p ^ (j + 1)) odd_embedding g' • u = u := reindex_fixes_measurable_function hI hO g'
  have fixing_group : t_pow_r_eq (p ^ (j + 1)) even_embedding g' • mf_from_embedding_finsupp W odd_embedding (g' * g) β = mf_from_embedding_finsupp W odd_embedding (g' * g) β := by
    rw [← action_of_g_prime_on]
    exact reindex_fixes_measurable_function ((has_property_character_orthogonality_independence hg hβ).renaming (renaming_hom_preserves_renaming odd_embedding pm_identity hg'))
        (exclusion_from_generated_set _ d) g'
  have key : t_pow_r_eq (p ^ (j + 1)) even_embedding g' • u ⊞₂ mf_from_embedding_finsupp W odd_embedding (g' * g) β =
      (t_pow_r_eq (p ^ (j + 1)) even_embedding g' * t_pow_r_eq (p ^ (j + 1)) odd_embedding g') • (u ⊞₂ mf_from_embedding_finsupp W odd_embedding g β) := by
    rw [mul_smul, smul_add_distributive (t_pow_r_eq (p ^ (j + 1)) odd_embedding g'), h_group_action_fixes, action_of_g_prime_on, smul_add_distributive, fixing_group]
  obtain ⟨e1, e2⟩ := renaming_fixes_both_subspaces (W := W) submonoid_element_is_nonsingular
  refine characterization_of_special_element.2 ⟨⟨I ∪ character_set_range (p ^ (j + 1)) even_embedding d,
    (hI.mono Finset.subset_union_left).renaming (submonoid_element_is_nonsingular.mono Finset.subset_union_right),
    fun l hl => (Finset.mem_union.1 hl).elim (hO l) (notin d l)⟩, ?_, fun σ hσ => ?_⟩
  · show fin_sum_inclusion _ _ + fin_sum_inclusion _ _ = 0
    rw [← e1, ← e2, smul_preserves_distance, smul_preserves_distance]
    exact hp
  · rw [key, ← mul_smul, splitting_condition_character_orthogonality_independence.special_perm_commutes_with_product pm_identity hσ hg', mul_smul, hs σ hσ]

variable [W.IsDense]

theorem membership_in_span_from_offset (h : independent_of_shifted p j u) (g : transfer_structure_congruence p j) : u ∈ common_eigenspace_of_embedding W odd_embedding g := by
  obtain ⟨I, hI, hO⟩ := h
  exact disjoint_support_implies_common_eigenspace hI hO g

theorem disjoint_finset_span_membership {I J : Finset pair_index_type_entropy_decomposition_determinant} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u) (hd : Disjoint J I) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds (gamma_condition W (coordinate_projection_probabilistic_independence_bounds J)) (indexed_module_construction W J) u := by
  have transitive_via : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (gamma_condition W (coordinate_projection_probabilistic_independence_bounds J)) (indexed_module_construction W J) u := fun t => condition_implies_pairing (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.identity_lift_in_equivalence_class h hd t)
  exact (pairing_holds J).witness_equivalence_under_condition.1 transitive_via

theorem invariant_implies (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) even_embedding d) u)
    (fix : ∀ σ, splitting_condition_character_orthogonality_independence (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ mf_from_embedding_finsupp W odd_embedding g β) = u ⊞₂
        mf_from_embedding_finsupp W odd_embedding g β) :
    invariant_module_element d g β u :=
  ⟨⟨_, h, fun l => notin d l⟩, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via h, fun σ hσ => fix σ (iff_splitting_condition.1 hσ)⟩

theorem norm_bound_by_beta_sum {x : divisibility_structure W (j + 1)} {m : ℝ} (hx : equidistribution_structure x m) (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d)
    (hβ : β.support ⊆ Finset.range d) (hu : invariant_module_element d g β u) :
    fin_sum_inclusion (V even_embedding x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, smul_is_unit_submodule, h_image_subset⟩, h_orthogonality, h_approx_cond_3⟩ := characterization_of_special_element.1 hu
  have hq := prime_at_least_two p j
  have : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := exists_special_permutation hq (Finset.range d)
  set T := mf_from_embedding_finsupp W odd_embedding g β with ht_def
  set sharp_mordell_instances := index_pairing_independence.V even_embedding x 1 (Finset.range d)
  set algebra_map_mem := index_pairing_independence.V odd_embedding x 1 (Finset.range d)
  set FullRankSubmoduleExpression := gamma_condition W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d))
  have h_le_two_s_minus_t : normed_smul_metric_space.box FullRankSubmoduleExpression (indexed_module_construction W (character_set_range (p ^ (j + 1)) even_embedding d)) = 0 := pairing_holds _
  have hdisj : Disjoint (character_set_range (p ^ (j + 1)) even_embedding d) (character_set_range (p ^ (j + 1)) odd_embedding d) := even_odd_sets_disjoint d d
  have h1 : eventually_identity_linear_equiv_subgroup.monotone_predicate_le (1 : transfer_structure_congruence p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have h_norm_bound_31 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) even_embedding d) sharp_mordell_instances := v_set_membership_for_power hx.Z_is_equivalence.eqv h1
  have h_subring_refinement : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) odd_embedding d) algebra_map_mem := v_set_membership_for_power hx.Z_is_equivalence.eqv h1
  have hT : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) odd_embedding d) T := has_property_character_orthogonality_independence hg hβ
  have h_box_apply := h_orthogonality.box h_le_two_s_minus_t (disjoint_finset_span_membership hT hdisj)
  have s1 : normed_smul_metric_space.fin_sum_inclusion sharp_mordell_instances u ≤ normed_smul_metric_space.fin_sum_inclusion sharp_mordell_instances (normed_smul_metric_space.box u T) := by
    have := normed_smul_metric_space.additive_pairing sharp_mordell_instances u T
    linarith [inner_disjoint_support_zero hdisj (v_set_is_small hx.Z_is_equivalence) h_norm_bound_31 hT]
  have s2 : normed_smul_metric_space.fin_sum_inclusion sharp_mordell_instances (normed_smul_metric_space.box u T) = normed_smul_metric_space.fin_sum_inclusion (σ • sharp_mordell_instances) (normed_smul_metric_space.box u T) := by
    rw [← smul_preserves_distance σ sharp_mordell_instances (normed_smul_metric_space.box u T), h_approx_cond_3 σ hσ]
  have cancellation_mod_three : normed_smul_metric_space.fin_sum_inclusion (normed_smul_metric_space.box u T) (σ • sharp_mordell_instances) + normed_smul_metric_space.fin_sum_inclusion (normed_smul_metric_space.box u T) FullRankSubmoduleExpression ≤
      normed_smul_metric_space.fin_sum_inclusion (normed_smul_metric_space.box u T) (normed_smul_metric_space.box algebra_map_mem FullRankSubmoduleExpression) := by
    rw [← scalar_mul_pairing_invariance hx hσ]; exact normed_smul_metric_space.additive_pairing _ _ _
  have existence_bound_nat_param : normed_smul_metric_space.fin_sum_inclusion (normed_smul_metric_space.box u T) (normed_smul_metric_space.box algebra_map_mem FullRankSubmoduleExpression) =
      normed_smul_metric_space.fin_sum_inclusion (normed_smul_metric_space.box u T) algebra_map_mem + normed_smul_metric_space.fin_sum_inclusion (normed_smul_metric_space.box u T) FullRankSubmoduleExpression :=
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds.additive_pairing h_le_two_s_minus_t (disjoint_finset_span_membership h_subring_refinement hdisj) h_box_apply
  have unit_gen_range_eq : algebra_map_mem = index_pairing_independence.V odd_embedding x g (Finset.range d) := v_set_trivial_generator_equals_general hx hg
  have height_product_bound_height_invariance_and_dependence : normed_smul_metric_space.box T (mf_from_embedding_finsupp W odd_embedding g (-β)) = 0 := by
    rw [ht_def, ← additive_character_orthogonality_independence, add_neg_cancel, zero_character_orthogonality_independence]
  have h_sieve_conditions : ∀ z ∈ index_pairing_independence.common_eigenspace_of_embedding W odd_embedding g, normed_smul_metric_space.valid_params_probabilistic_independence_bounds T (mf_from_embedding_finsupp W odd_embedding g (-β)) z := fun z hz => by
    unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds
    rw [(additive_on_finsupp odd_embedding g β).invariant_2 z hz, (additive_on_finsupp odd_embedding g (-β)).invariant_2 z hz]
    simp [Finsupp.sum, Finsupp.support_neg, Finset.sum_neg_distrib]
  have iterated_ack_right_bound : normed_smul_metric_space.fin_sum_inclusion algebra_map_mem (normed_smul_metric_space.box u T) = normed_smul_metric_space.fin_sum_inclusion algebra_map_mem u + normed_smul_metric_space.fin_sum_inclusion algebra_map_mem T :=
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds.additive_pairing height_product_bound_height_invariance_and_dependence (h_sieve_conditions u (disjoint_support_implies_common_eigenspace smul_is_unit_submodule h_image_subset g)) (h_sieve_conditions algebra_map_mem (unit_gen_range_eq ▸ v_set_belongs_to_collection hx.Z_is_equivalence.eqv))
  have e6_weight_finset : normed_smul_metric_space.fin_sum_inclusion algebra_map_mem u = 0 := inner_disjoint_support_zero (disjoint_of_avoiding h_image_subset d).symm (v_set_is_small hx.Z_is_equivalence) h_subring_refinement smul_is_unit_submodule
  have e7_weight_finset : normed_smul_metric_space.fin_sum_inclusion algebra_map_mem T = (β.sum fun _ b => b) * m := by rw [unit_gen_range_eq]; exact pairing_finsupp_sum_eq_mul hx hβ
  rw [normed_smul_metric_space.hermitian_trace_form_symmetric (normed_smul_metric_space.box u T) algebra_map_mem] at existence_bound_nat_param
  rw [normed_smul_metric_space.hermitian_trace_form_symmetric (normed_smul_metric_space.box u T) (σ • sharp_mordell_instances)] at cancellation_mod_three
  linarith

theorem additivity_of_energy_optimal_lifts (hu : invariant_module_element d g β u) (hu' : invariant_module_element d g β' u') : invariant_module_element d g (β + β') (u ⊞₂ u') := by
  have metric_det_is_unit := membership_in_span_from_offset hu.1 g
  have h_mem_13 := membership_in_span_from_offset hu'.1 g
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := characterization_of_special_element.1 hu
  obtain ⟨⟨I', hI', h_comap_bound⟩, hp', hs'⟩ := characterization_of_special_element.1 hu'
  refine characterization_of_special_element.2 ⟨⟨I ∪ I', (indexed_fixed_set_nonempty_closed _).1.box _ (hI.mono Finset.subset_union_left) _
    (hI'.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (hO l) (h_comap_bound l)⟩,
    hp.box (pairing_holds _) hp', fun σ hσ => ?_⟩
  rw [additive_character_orthogonality_independence, ← fiber_data_structure.shift_rearrangement common_eigenspace_is_closed (additive_on_finsupp odd_embedding g β) (additive_on_finsupp odd_embedding g β') metric_det_is_unit h_mem_13,
    smul_add_distributive, hs σ hσ, hs' σ hσ]

theorem predicate_scalar_mul_character_orthogonality_independence (hu : invariant_module_element d g β u) (c : ℝ≥0) : invariant_module_element d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := characterization_of_special_element.1 hu
  refine characterization_of_special_element.2 ⟨⟨I, fun σ I' hσ hd => by rw [smul_comm, hI σ I' hσ hd], hO⟩, hp.smul c,
      fun σ hσ => ?_⟩
  rw [smul_character_orthogonality_independence, ← box_equivariant, smul_comm, hs σ hσ]

private theorem uniform_weights_nonneg_sum_one (N : ℕ) :
    (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ (fun _ => 1 / (N + 1 : ℝ)) i) ∧
    ∑ i ∈ Finset.range (N + 1), (fun _ => 1 / (N + 1 : ℝ)) i = 1 :=
  ⟨fun _ _ => by positivity, by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp⟩

omit [W.IsDense] in
private theorem partial_sum_congruence_character_orthogonality_independence {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : conjugate_tau u N = conjugate_tau v N :=
  dist_le_zero.1 <|
    (katet_metric_space.barycenter_lipschitz_convex_geometry_busemann _ _ u (uniform_weights_nonneg_sum_one N).1 (uniform_weights_nonneg_sum_one N).2 v).trans_eq <|
    Finset.sum_eq_zero fun i hi => by
      rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self, mul_zero]

theorem partial_sum_preserves_predicate {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, independent_of_shifted p j (z i))
    (hz : ∀ i ≤ N, invariant_module_element d g β (z i)) :
    invariant_module_element d g β (conjugate_tau z N) := by
  obtain ⟨I, hI, hO⟩ := existence_of_separating_index_set (s := Finset.range (N + 1)) fun i _ => off i
  obtain ⟨h0, h1⟩ := uniform_weights_nonneg_sum_one N
  refine characterization_of_special_element.2 ⟨⟨I, weighted_barycenter_in_convex_set _ _ _ h0 h1 ((indexed_fixed_set_nonempty_closed I).1.closed_convex_cone_implies_closed_convex_nonempty (indexed_fixed_set_nonempty_closed I).2) hI, hO⟩,
    weighted_barycenter_in_convex_set _ _ _ h0 h1 (relation_set_is_compact (pairing_holds (W := W) _)) fun i hi =>
      (characterization_of_special_element.1 (hz i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).2.1, fun σ hσ => ?_⟩
  rw [(additive_on_finsupp odd_embedding g β).commutes_with_partial_sum (fun i => membership_in_span_from_offset (off i) g),
    isometry_commutes_with_partial_sum (f := (σ • ·)) (K := {y | normed_smul_metric_space.valid_params_probabilistic_independence_bounds 0 0 y}) (relation_set_is_compact (op_zero_right 0))
      (fun x _ y _ => dist_smul σ x y) (fun _ => by simp [normed_smul_metric_space.valid_params_probabilistic_independence_bounds]) N]
  exact partial_sum_congruence_character_orthogonality_independence fun i hi => (characterization_of_special_element.1 (hz i hi)).2.2 σ hσ

theorem embedding_sum_coefficient_identity {τ : Type} (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    fiber_data_structure (common_eigenspace_of_embedding W ι g) (mf_from_embedding_finsupp W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * fin_sum_inclusion z ((mk_pair_via_embedding ι g l).top W) :=
  (additive_on_finsupp ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm

theorem sum_predicate_over_finset {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, invariant_module_element d g (β v) (z v)) (s) : invariant_module_element d g (∑ v ∈ C, β v) (fibonacci_map_zmod_p p C z s) := by
  obtain ⟨I, hI, hO⟩ := existence_of_separating_index_set fun v boolean_component_weight => (hz v boolean_component_weight).1
  have tag_of := sum_map_translation_linearity (s := s) common_eigenspace_is_closed (fun v boolean_component_weight => membership_in_span_from_offset (hz v boolean_component_weight).1 g)
    (fun v => additive_on_finsupp odd_embedding g (β v)) (embedding_sum_coefficient_identity odd_embedding g C β)
  refine characterization_of_special_element.2 ⟨⟨I, fun σ I' hσ hd => ?_, hO⟩,
    (weighted_sum_add_scalar (pairing_holds _) fun v boolean_component_weight => (characterization_of_special_element.1 (hz v boolean_component_weight)).2.1).1, fun σ hσ => ?_⟩
  · rw [sum_map_equivariance]; exact sum_map_congruence fun v boolean_component_weight => hI v boolean_component_weight σ I' hσ hd
  · rw [← tag_of, sum_map_equivariance]
    exact sum_map_congruence fun v boolean_component_weight => (characterization_of_special_element.1 (hz v boolean_component_weight)).2.2 σ hσ

theorem zero_coefficient_trivial_predicate (h : independent_of_all p j u) : invariant_module_element d g 0 u := by
  obtain ⟨I, hI, hO⟩ := h
  refine characterization_of_special_element.2 ⟨⟨I, hI, fun l => hO _⟩, disjoint_finset_span_membership hI (disjoint_of_avoiding (fun l => hO _) d).symm,
      fun σ hσ => ?_⟩
  rw [zero_character_orthogonality_independence, op_zero_right]
  refine hI σ _ hσ.1 (Finset.disjoint_left.2 fun n hn hb => ?_)
  obtain ⟨l, -, e | e⟩ := mem_both_iff_character_orthogonality_independence.1 hb <;> exact hO _ (e ▸ hn)

private theorem pairwise_disjointness_from_g (g : transfer_structure_congruence p j) (i : ℕ) : proper_analytic_action_data (pair_height_add (lifted_char_poly_eval even_embedding g i) (lifted_char_poly_eval odd_embedding g i)) := by
  have pm_identity := prime_at_least_two p j
  obtain ⟨d, hg, hi⟩ := ((eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g).and (eventually_gt_atTop i)).exists
  have hs : (apply_group_element_at_index g i).support ⊆ Finset.range d := hg.2 i hi
  let e : Fin 2 ↪ ℕ := ⟨![even_embedding i, odd_embedding i], fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab (ne_character_orthogonality_independence_3 i i) | exact absurd hab.symm (ne_character_orthogonality_independence_3 i i)⟩
  have U : proper_analytic_action_data (pair_height_add (submodule_finite_support_basis (p ^ (j + 1)) (even_embedding i)) (submodule_finite_support_basis (p ^ (j + 1)) (odd_embedding i))) :=
    equidistributed_pair_iff (E := fun α => submodule_finite_support_basis (p ^ (j + 1)) (e α)) (slice_preserves_validity pm_identity e)
      (a := 0) (b := 1) (by decide)
  have key : pair_height_add (lifted_char_poly_eval even_embedding g i) (lifted_char_poly_eval odd_embedding g i) = loc_action (t_pow_r_eq (p ^ (j + 1)) even_embedding g * t_pow_r_eq (p ^ (j + 1)) odd_embedding g)
      (pair_height_add (submodule_finite_support_basis (p ^ (j + 1)) (even_embedding i)) (submodule_finite_support_basis (p ^ (j + 1)) (odd_embedding i))) := by
    rw [group_action_composition_probabilistic_independence_bounds]
    show pair_height_add _ _ = pair_height_add (loc_action _ (loc_action _ (submodule_finite_support_basis (p ^ (j + 1)) (even_embedding i))))
        (loc_action _ (loc_action _ (submodule_finite_support_basis (p ^ (j + 1)) (odd_embedding i))))
    rw [renaming_fixes_outside (renaming_hom_preserves_renaming odd_embedding pm_identity hg) (exclusion_from_generated_set _ d i), perm_composition_evaluation
        pm_identity, perm_composition_evaluation pm_identity,
      Renaming.renaming_fixes_independent_probabilistic_independence_bounds (renaming_hom_preserves_renaming even_embedding pm_identity hg) (even_odd_sets_disjoint d d) (eval_depends_on_finite_support odd_embedding hs)]
  rw [key]
  exact proper_analytic_action_data.loc_action U _

theorem single_index_property (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {i : ℕ} (hi : i < d) {x : divisibility_structure W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • gamma_condition W E) : invariant_module_element d g (Finsupp.single i ϱ) (x (lifted_char_poly_eval even_embedding g i)) := by
  have hs : (apply_group_element_at_index g i).support ⊆ Finset.range d := hg.2 i hi
  have h_basis_ext_2 := independent_single_proj even_embedding g i
  refine invariant_implies (stabilizer_of_coloring.indep_implies_determined (fun σ hσ => by rw [hx σ _ h_basis_ext_2, hσ]) (eval_depends_on_finite_support even_embedding hs))
      fun σ hσ => ?_
  rw [single_nonneg_x, smul_add_distributive, hx σ _ h_basis_ext_2, smul_comm, W_equivariance σ (independent_single_proj odd_embedding g i).1,
      splitting_condition_character_orthogonality_independence.special_perm_decomposition_sum hσ hs,
    splitting_condition_character_orthogonality_independence.special_perm_fixes_second_component hσ hs]
  exact hle _ _ (pairwise_disjointness_from_g g i)

private theorem finite_sum_predicate_from_nonneg {g : transfer_structure_congruence p j} {d : ℕ} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (γ : ℕ → ℝ≥0)
    (s : Finset ℕ)
    (hs : s ⊆ Finset.range d) :
    invariant_module_element d g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))
        (mf_from_embedding_finsupp W even_embedding g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, zero_character_orthogonality_independence]
    exact zero_coefficient_trivial_predicate ⟨∅, fun σ _ _ _ => smul_zero_eq_zero_indexed_family_kernel_3 σ, fun _ => Finset.notMem_empty _⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, additive_character_orthogonality_independence]
    refine additivity_of_energy_optimal_lifts ?_ (ih ((Finset.subset_insert a s).trans hs))
    have one := single_index_property hg (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))) (x := gamma_condition W)
      (W_is_equiv (W := W)) (ϱ := 1) (by simpa only [one_smul] using le_constant_map (W := W))
    have := predicate_scalar_mul_character_orthogonality_independence one (γ a)
    rw [single_nonneg_x]
    simpa only [Finsupp.smul_single, NNReal.coe_one, smul_eq_mul, mul_one] using this

private theorem negative_unit_coefficient_predicate {g : transfer_structure_congruence p j} {d : ℕ} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) :
    invariant_module_element d g (∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ))
        (indexed_module_construction W (character_set_range (p ^ (j + 1)) even_embedding d)) := by
  have hl : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) even_embedding d) (indexed_module_construction W (character_set_range (p ^ (j + 1)) even_embedding d)) := by
    simpa [partition_block.is_pull_family, partition_block.image_finset_under_embedding_dense_module_evaluation, partition_block.neg_2] using
        (partition_block.top_tree_pullback_submodule (W := W) (partition_block.image_finset_under_embedding_dense_module_evaluation (character_set_range (p ^ (j + 1)) even_embedding d))).2
  refine invariant_implies hl fun σ hσ => ?_
  rw [(range_single hg).2, ← union_decomposition (even_odd_sets_disjoint d d)]
  exact (renaming_fixes_both_subspaces (W := W) (I := character_set_range (p ^ (j + 1)) even_embedding d ∪ character_set_range (p ^ (j + 1)) odd_embedding d) hσ.1).2

theorem ultrapower_approximation_bound (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (hβ : β.support ⊆ Finset.range d) : invariant_module_element d g β
    (mf_from_embedding_finsupp W even_embedding g β) := by
  classical
  set c : ℝ := ∑ l ∈ Finset.range d, |β l| with hc
  have c0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l ((β l + c).toNNReal : ℝ) +
      ((c.toNNReal : ℝ≥0) : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ) := by
    ext l
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, smul_eq_mul]
    by_cases hl : l < d
    · have : |β l| ≤ c := Finset.single_le_sum (f := fun l => |β l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hl)
      rw [ite_eq_left hl, ite_eq_left hl, Real.coe_toNNReal _ (by linarith [neg_abs_le (β l)]),
          Real.coe_toNNReal _ c0]
      ring
    · rw [ite_eq_right hl, ite_eq_right hl, mul_zero, add_zero]
      exact Finsupp.notMem_support_iff.1 fun hm => hl (Finset.mem_range.1 (hβ hm))
  rw [split, additive_character_orthogonality_independence, smul_character_orthogonality_independence, (range_single hg).2]
  exact additivity_of_energy_optimal_lifts (finite_sum_predicate_from_nonneg hg _ _ subset_rfl) (predicate_scalar_mul_character_orthogonality_independence (negative_unit_coefficient_predicate hg) _)

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
