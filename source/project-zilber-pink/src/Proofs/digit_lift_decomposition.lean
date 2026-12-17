module

public import Proofs.probabilistic_independence

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (bounded_prime_predicate)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (disjoint_dependence_implies_independence)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (identity_lift_in_equivalence_class)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_cone_with_addition
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_cone_with_addition (span_of_finset_pairwise)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_cone_with_addition
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (exists_normed_set_containing_family weighted_avg_insert_decompose)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence.pair_integral_fixed
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence.pair_integral_fixed (symm)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence.pair_integral_fixed
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence (pair_integral_fixed_zero)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j d : ℕ}

namespace conditional_lift_independence
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence

theorem dense_finset_coverage [W.IsDense] {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds (indexed_module_construction W I) (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) y := by
  have hk := partition_block.predicate_implies_measure_equality (W := W) (membership_iff_characterization.2 hy)
  rw [top_of_construction_eq, bottom_of_construction_eq] at hk
  exact ((pairing_holds I).witness_equivalence_under_condition.1 hk).symm

theorem lift_sum_eq_zero (I : Finset pair_index_type_entropy_decomposition_determinant) : indexed_module_construction W I ⊞₂ gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) = 0 :=
  (pairing_holds I).symm

theorem assoc_lift_add [W.IsDense] {I : Finset pair_index_type_entropy_decomposition_determinant} {x y : W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) : x ⊞₂ (y ⊞₂ indexed_module_construction W I) = x ⊞₂ y ⊞₂ indexed_module_construction W I :=
  (normed_smul_metric_space.valid_params_probabilistic_independence_bounds.shift_associativity (lift_sum_eq_zero I) (dense_finset_coverage hx) (dense_finset_coverage hy)).symm

theorem digit_decomposition {g : transfer_structure_congruence p j} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {i : ℕ} (hi : i < d) : (mk_pair_via_embedding even_embedding g i).neg_2 W =
    span_of_finset_pairwise ((Finset.range d).erase i) (fun i' => gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g i'))) ⊞₂
      indexed_module_construction W (character_set_range (p ^ (j + 1)) even_embedding d) := by
  have hq := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
  have hdis : Disjoint ({trace_JAJA (p ^ (j + 1)) (even_embedding i)} : Finset pair_index_type_entropy_decomposition_determinant)
      (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding ((Finset.range d).erase i)) := by
    rw [Finset.disjoint_singleton_left, image_finset_under_embedding_independent_family_triangular_decomposition, Finset.mem_image]
    rintro ⟨a, ha, e⟩
    exact (Finset.mem_erase.1 ha).1 (even_embedding.injective (by simpa [trace_JAJA] using congrArg Prod.snd e))
  have h_product_bound_7 : ({trace_JAJA (p ^ (j + 1)) (even_embedding i)} : Finset pair_index_type_entropy_decomposition_determinant) ∪
      image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding ((Finset.range d).erase i) = character_set_range (p ^ (j + 1)) even_embedding d := by
    rw [← Finset.insert_eq, character_set_range]
    conv_rhs => rw [← Finset.insert_erase (Finset.mem_range.2 hi)]
    rw [Finset.image_insert]
  show (t_pow_r_eq _ even_embedding g) • indexed_module_construction W {trace_JAJA (p ^ (j + 1)) (even_embedding i)} = _
  rw [I_decomposition hdis, h_product_bound_7, smul_add_distributive, group_action_on_shifted_closure]
  exact congrArg _ (dense_module_embedding.renaming_fixes_set (renaming_hom_preserves_renaming even_embedding hq hg))

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j}
  (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {g : transfer_structure_congruence p j}

include h hG

theorem exists_good_element_independent_family_triangular_decomposition {L : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    is_nonpositive_on_special_set (has_relatively_compact_range D η l j L) ∧ stabilizer_of_coloring L (has_relatively_compact_range D η l j L) :=
  ⟨(good_function_structure_probabilistic_independence_bounds.modified_gauss_sum_property_global h hG).valid_implies_well_formed L hL, Eqv.span_implies (good_function_structure_probabilistic_independence_bounds.modified_gauss_sum_property_global h hG).eqv hL⟩

theorem satisfies_relation {L : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) : pair_integral_fixed L (lift_one_plus G L) (has_relatively_compact_range D η l j L) :=
  ⟨(good_function_structure_probabilistic_independence_bounds.transform_G_has_property h hG).valid_implies_well_formed L hL, (exists_good_element_independent_family_triangular_decomposition h hG hL).1,
    by rw [good_function_structure_probabilistic_independence_bounds.transform_G_decomposition h hG hL]; exact constant_map_is_equimeasurable.valid_implies_well_formed L hL, Eqv.span_implies (good_function_structure_probabilistic_independence_bounds.transform_G_has_property h hG).eqv hL,
    (exists_good_element_independent_family_triangular_decomposition h hG hL).2⟩

theorem sum_support_subset_properties (g : transfer_structure_congruence p j) (s : Finset ℕ) {t : Finset ℕ}
    (ht : ∀ i ∈ s, (apply_group_element_at_index g i).support ⊆ t) :
    is_nonpositive_on_special_set (span_of_finset_pairwise s fun i => has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i))) ∧
      stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding t)) (span_of_finset_pairwise s fun i => has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i))) :=
  ⟨(product_map_conditional_expectation (independence_of_family_from_finset g s) fun i _ => pair_integral_fixed.symm (satisfies_relation h hG (composed_map_independence g i))).1,
    convex_cone_with_addition.span_of_finset_pairwise (fixed_set_of_cocycle_nonempty_closed _).1 fun i hi =>
      stabilizer_of_coloring.mono (exists_good_element_independent_family_triangular_decomposition h hG (composed_map_independence g i)).2 (depends_on_implies_membership (depends_on_support_subset even_embedding (ht i hi)))⟩

theorem decompose_G_range (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) :
    canonical_truncated_mf G d = span_of_finset_pairwise (Finset.range d) fun i => lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g i)) := by
  show select_good_mf G (local_data_structure_p_adic_valuation_galois_2 p d) d = _
  rw [equals_probabilistic_independence_bounds_3 h hG (full_range_ghost_cone hg), product_expansion_via_conditional_lift]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun i hi => congrFun (conditional_lift_true_eq_keep G hi) _

theorem G_plus_sum_equals_lift (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) :
    canonical_truncated_mf G d ⊞₂ span_of_finset_pairwise (Finset.range d) (fun i => has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i))) =
      gamma_condition W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d)) := by
  rw [decompose_G_range h hG hg, closure_of_range_decomposition even_embedding hg,
    (product_map_conditional_expectation (independence_of_family_from_finset g _) fun i _ => satisfies_relation h hG (composed_map_independence g i)).2.2]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun i _ => good_function_structure_probabilistic_independence_bounds.transform_G_decomposition h hG (composed_map_independence g i)

theorem submodule_in_support {cartan_matrix_condition : Submodule (ZMod p) (finsupp_zmod_p p)} (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) even_embedding d) (select_good_mf G cartan_matrix_condition d) :=
  stabilizer_of_coloring.indep_implies_determined (independence_support_nonneg h hG hB).2.1 (depends_on_projection _)

end conditional_lift_independence

open conditional_lift_independence

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j}
  (hG : good_function_structure_probabilistic_independence_bounds D η l j G)

include h hG

private theorem up_preserves_property_probabilistic_independence_bounds {n : ℕ} (hn : d ≤ n) :
    partition_block.bounded_prime_predicate W (partition_block.image_finset_under_embedding_dense_module_evaluation (character_set_range (p ^ (j + 1)) even_embedding d)) (G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds n))) := by
  have hU : proper_analytic_action_data (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds (p := p) (j := j) n)) :=
    nonzero_implies_independent (by rw [coeff_of_single]; exact Finsupp.single_ne_zero.2 one_ne_zero)
  refine stabilizer_of_coloring.identity_lift_in_equivalence_class (Eqv.span_implies (good_function_structure_probabilistic_independence_bounds.G_up_properties h hG j.le_succ).1.eqv hU)
    (independent_family_measure.disjoint_dependence_implies_independence ?_ (depends_on_support_subset even_embedding (s := {n}) ?_))
  · simp only [character_set_range, image_finset_under_embedding_independent_family_triangular_decomposition, Finset.disjoint_left, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, rfl, e⟩
    have := even_embedding.injective (by simpa [trace_JAJA] using congrArg Prod.snd e)
    omega
  · rw [single_finsupp_probabilistic_independence_bounds]; exact Finsupp.support_single_subset

theorem main_construction_properties_probabilistic_independence_bounds_3 {g : transfer_structure_congruence p j} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (canonical_truncated_mf G d) (shifted_mf_with_correction D η l g d) ∧ is_nonpositive_on_special_set (shifted_mf_with_correction D η l g d) ∧
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) even_embedding d) (shifted_mf_with_correction D η l g d) ∧
    (∀ cartan_matrix_condition d', cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d → d ≤ d' → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (canonical_truncated_mf G d) (shifted_mf_with_correction D η l g d) (select_good_mf G cartan_matrix_condition d')) ∧
    ∀ a : localization_at_prime_derivation_existence_localization p j, reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0 → a.support ⊆ Finset.range d →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (canonical_truncated_mf G d) (shifted_mf_with_correction D η l g d) (G.up (j + 1) (lift_to_zmod_p_pow a)) := by
  obtain ⟨h_c0_le_n, h_deriv_range⟩ :=
    sum_support_subset_properties h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have trans_basis_struct : is_nonpositive_on_special_set (canonical_truncated_mf G d) ∧ (partition_block.image_finset_under_embedding_dense_module_evaluation (character_set_range (p ^ (j + 1)) even_embedding d)).is_pull_family (canonical_truncated_mf G d) :=
    ⟨(independence_support_nonneg h hG le_rfl).1, membership_iff_characterization.2 (submodule_in_support h hG le_rfl)⟩
  have hc := swap_sum_components trans_basis_struct ⟨h_c0_le_n, membership_iff_characterization.2 (stabilizer_of_coloring.indep_implies_determined h_deriv_range (depends_on_projection _))⟩
    (by rw [top_of_construction_eq]; exact G_plus_sum_equals_lift h hG hg)
  rw [bottom_of_construction_eq, top_of_construction_eq] at hc; obtain ⟨h_le_two_s_minus_t, hN, hon, h_weyl_norm⟩ := hc
  refine ⟨h_le_two_s_minus_t, hN, membership_iff_characterization.1 hon, fun cartan_matrix_condition d' hB hd => ?_, fun a ha hs => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base => exact (h_weyl_norm _ (membership_iff_characterization.2 (submodule_in_support h hG hB))).2 (by
        rw [pairing_of_up_equals_pairing_of_G h hG hB]; linarith [(independence_support_nonneg h hG hB).2.2 _ ⟨_, h_deriv_range⟩])
    | succ n hn ih =>
      rw [recursive_step_probabilistic_independence_bounds h hG (hB.trans (trunc_monotone hn))]
      exact h_le_two_s_minus_t.between_add_closed ih (orthogonal_in_cone_inner_product_zero h_le_two_s_minus_t trans_basis_struct ⟨hN, hon⟩ (up_preserves_property_probabilistic_independence_bounds h hG hn)).1
  obtain ⟨g', s', i, block_sign_matrix, hi, rfl⟩ :=
    good_map_represents_vector (bot_le : (⊥ : Submodule (ZMod p) (finsupp_zmod_p p)) ≤ local_data_structure_p_adic_valuation_galois_2 p d) ha hs
  have bound_monotone_exponent := good_function_structure_probabilistic_independence_bounds.G_up_properties h hG j.le_succ
  have h_all_in_k0 := composed_map_independence g' i
  have hfix : stabilizer_of_coloring (lift_to_zmod_p_pow (apply_group_element_at_index g' i)) (divisibility_structure.up (j + 1) G (lift_to_zmod_p_pow (apply_group_element_at_index g' i))) := Eqv.span_implies bound_monotone_exponent.1.eqv h_all_in_k0
  refine (h_weyl_norm _ (membership_iff_characterization.2 (stabilizer_of_coloring.indep_implies_determined hfix (depends_on_support_subset even_embedding hs)))).2 ?_
  have htop : normed_smul_metric_space.fin_sum_inclusion (divisibility_structure.up (j + 1) G (lift_to_zmod_p_pow (apply_group_element_at_index g' i))) (gamma_condition W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d))) =
      j * log_ratio_expr η := by
    rw [closure_of_range_decomposition even_embedding block_sign_matrix.1, hermitian_trace_form_symmetric,
      (product_map_single_coord_update (independence_of_family_from_finset g' (Finset.range d))
        (fun i' _ => ⟨constant_map_is_equimeasurable.valid_implies_well_formed _ (composed_map_independence g' i'), Eqv.span_implies constant_map_is_equimeasurable.eqv (composed_map_independence g' i')⟩)
        (Finset.mem_range.2 hi) (pair_integral_fixed.symm (independent_family_membership h_all_in_k0 ⟨bound_monotone_exponent.1.valid_implies_well_formed _ h_all_in_k0, hfix⟩))).1]
    exact bound_monotone_exponent.2.2.2.2.1 _ h_all_in_k0
  have boolean_component_weight : normed_smul_metric_space.fin_sum_inclusion (canonical_truncated_mf G d) (divisibility_structure.up (j + 1) G (lift_to_zmod_p_pow (apply_group_element_at_index g' i))) = j * log_ratio_expr η :=
    pairing_up_lift_eq_j_times_eta h hG le_rfl ha hs
  rw [htop, hermitian_trace_form_symmetric _ (canonical_truncated_mf G d), boolean_component_weight]
  linarith [nonneg_pairing_probabilistic_independence_bounds_3 bound_monotone_exponent.1 bound_monotone_exponent.2.1 h_all_in_k0 (⟨_, h_deriv_range⟩ : exists_coloring_stabilizer_probabilistic_independence_bounds_3 _)]

theorem conditional_lift_independence.digit_correction_exists {g : transfer_structure_congruence p j} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {i : ℕ} (hi : i < d) :
    ∃ c : W.M.F, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d)) c ∧
      lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).neg_2 W =
        (canonical_truncated_mf G d ⊞₂ c) ⊞₂ indexed_module_construction W (character_set_range (p ^ (j + 1)) even_embedding d) := by
  have hfi := fun i' => satisfies_relation h hG (composed_map_independence g i')
  have h_mem_t_2 : ∀ i' ∈ Finset.range d, ∀ x : W.M.F, stabilizer_of_coloring (lift_to_zmod_p_pow (apply_group_element_at_index g i')) x →
      stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d)) x := fun i' hi' x hx =>
    stabilizer_of_coloring.mono hx (depends_on_implies_membership (depends_on_support_subset even_embedding (hg.2 i' (Finset.mem_range.1 hi'))))
  let u := fun i' => if i' = i then lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g i')) else gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g i'))
  let c' := fun i' => if i' = i then 0 else has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i'))
  refine ⟨span_of_finset_pairwise (Finset.range d) c', convex_cone_with_addition.span_of_finset_pairwise (fixed_set_of_cocycle_nonempty_closed _).1 fun i' hi' => ?_, ?_⟩
  · dsimp only [c']; split_ifs
    exacts [(fixed_set_of_cocycle_nonempty_closed _).1.zero, h_mem_t_2 i' hi' _ (exists_good_element_independent_family_triangular_decomposition h hG (composed_map_independence g i')).2]
  obtain ⟨K, hK, term_zufvih, -⟩ := exists_normed_set_containing_family (independence_of_family_from_finset g (Finset.range d)) (x := fun a => u a) fun a => by
    dsimp only [u]; split_ifs
    exacts [⟨(hfi a).valid_implies_well_formed, (hfi a).fix⟩,
      ⟨constant_map_is_equimeasurable.valid_implies_well_formed _ (composed_map_independence g a), Eqv.span_implies constant_map_is_equimeasurable.eqv (composed_map_independence g a)⟩]
  have h_algebraic_indep_2 := weighted_avg_insert_decompose hK (Finset.notMem_erase i (Finset.range d)) (u := u) fun i' hi' =>
    term_zufvih ⟨i', Finset.insert_erase (Finset.mem_range.2 hi) ▸ hi'⟩
  rw [Finset.insert_erase (Finset.mem_range.2 hi)] at h_algebraic_indep_2
  have hL : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) even_embedding d)
      (span_of_finset_pairwise ((Finset.range d).erase i) fun i' => gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g i'))) :=
    stabilizer_of_coloring.indep_implies_determined (convex_cone_with_addition.span_of_finset_pairwise (fixed_set_of_cocycle_nonempty_closed _).1 fun i' hi' => h_mem_t_2 i' (Finset.mem_of_mem_erase hi') _
      (Eqv.span_implies constant_map_is_equimeasurable.eqv (composed_map_independence g i'))) (depends_on_projection _)
  rw [digit_decomposition hg hi,
    assoc_lift_add (stabilizer_of_coloring.indep_implies_determined (h_mem_t_2 i (Finset.mem_range.2 hi) _ (hfi i).fix) (depends_on_projection _)) hL,
    decompose_G_range h hG hg,
    (product_map_conditional_expectation (Z := fun i' => lift_to_zmod_p_pow (apply_group_element_at_index g i')) (independence_of_family_from_finset g (Finset.range d)) fun i' _ => ?_).2.2]
  · congr 1
    rw [show (span_of_finset_pairwise ((Finset.range d).erase i) fun i' => gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g i'))) =
        span_of_finset_pairwise ((Finset.range d).erase i) u from
      finite_sum_congruence_scaled_grid_lattice_3 fun i' hi' => by simp [u, Finset.ne_of_mem_erase hi'],
      ← show u i = lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g i)) by simp [u], ← h_algebraic_indep_2]
    exact finite_sum_congruence_scaled_grid_lattice_3 fun i' _ => by by_cases e : i' = i <;>
      simp [u, c', e, normed_smul_metric_space.op_commutativity _ (0 : W.M.F), normed_smul_metric_space.midpoint_zero_left,
        good_function_structure_probabilistic_independence_bounds.transform_G_decomposition h hG (composed_map_independence g i')]
  · dsimp only [c']; split_ifs
    exacts [pair_integral_fixed_zero (hfi i').valid_implies_well_formed (hfi i').fix, satisfies_relation h hG (composed_map_independence g i')]

theorem digit_element_vanishing (g : transfer_structure_congruence p j) (i : ℕ) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i))) (lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).neg_2 W) ∧
    ∀ᶠ d in atTop, ∀ cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d, fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i))) = 0 ∧
      fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) (lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).neg_2 W) = 0 := by
  have bilinear_form_neg_left := satisfies_relation h hG (composed_map_independence g i)
  have base_result_concludes_main_package := (swap_sum_components ⟨bilinear_form_neg_left.nonpos_on_special, bilinear_form_neg_left.fix'.on (is_property_of_construction g i).ge⟩ ⟨bilinear_form_neg_left.valid_implies_well_formed, bilinear_form_neg_left.fix.on (is_property_of_construction g i).ge⟩
      (by rw [normed_smul_metric_space.op_commutativity, good_function_structure_probabilistic_independence_bounds.transform_G_decomposition h hG (composed_map_independence g i), (is_property_of_construction g i).top])).1
  refine ⟨base_result_concludes_main_package, ?_⟩
  filter_upwards [eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g, eventually_gt_atTop i] with d hg hi cartan_matrix_condition hB
  have hz := independence_support_nonneg h hG hB
  have hnn : ∀ i' ∈ Finset.range d, 0 ≤ fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i'))) :=
    fun i' _ => hz.2.2 _ ((exists_good_element_independent_family_triangular_decomposition h hG (composed_map_independence g i')).2.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (is_property_of_construction g i').unit_avoidance_subset)
  have hsum := pairing_finset_sum (select_good_mf G cartan_matrix_condition d) (Finset.range d) fun i' => has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i'))
  have h2 := normed_smul_metric_space.additive_pairing (select_good_mf G cartan_matrix_condition d) (canonical_truncated_mf G d)
    (span_of_finset_pairwise (Finset.range d) fun i' => has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i')))
  rw [G_plus_sum_equals_lift h hG hg, pairing_of_up_equals_pairing_of_G h hG hB] at h2
  have ha := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by linarith [Finset.sum_nonneg hnn]) i
    (Finset.mem_range.2 hi)
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · have h3 := normed_smul_metric_space.additive_pairing (select_good_mf G cartan_matrix_condition d) (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i)))
      (lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).neg_2 W)
    rw [show _ ⊞₂ _ = (0 : W.M.F) from base_result_concludes_main_package, normed_smul_metric_space.inner_zero_right_normed_cone_structure_3] at h3; linarith
  · obtain ⟨c, hc, e⟩ := digit_correction_exists h hG hg hi
    have hVc : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d)) (canonical_truncated_mf G d ⊞₂ c) :=
      (fixed_set_of_cocycle_nonempty_closed _).1.box _ (independence_support_nonneg h hG le_rfl).2.1 _ hc
    have hp := dense_finset_coverage (W := W) (submodule_in_support h hG hB); unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at hp
    rw [e, normed_smul_metric_space.valid_params_probabilistic_independence_bounds.additive_pairing (lift_sum_eq_zero _) (dense_finset_coverage (stabilizer_of_coloring.indep_implies_determined hVc (depends_on_projection _)))
      (dense_finset_coverage (submodule_in_support h hG hB))]
    linarith [normed_smul_metric_space.additive_pairing (select_good_mf G cartan_matrix_condition d) (canonical_truncated_mf G d) c, hz.2.2 c ⟨_, hc⟩, pairing_of_up_equals_pairing_of_G h hG hB]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
