module

public import Proofs.shift_independence_orbit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j d : ℕ}

namespace conditional_lift_independence
theorem dense_implies_membership_in_span [W.IsDense] {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y) :
    normed_smul_metric_space.sieve_parameter_conditions (indexed_module_construction W I) (kernel_quotient_path_construction W (main_implication_from_degree I)) y := normed_smul_metric_space.sieve_parameter_conditions.symm (((measure_outer_measure_finset_relation I).step_decomposition_iff y).1 hy.step_bound_transfer)
theorem complement_sup_eq_zero (I : Finset pair_index_type_entropy_decomposition_determinant) : indexed_module_construction W I ⊞₂ kernel_quotient_path_construction W (main_implication_from_degree I) = 0 := (add2_comm _ _).trans (measure_outer_measure_finset_relation I)
theorem associativity_with_span_shift [W.IsDense] {I : Finset pair_index_type_entropy_decomposition_determinant} {x y : W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x) (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y) :
    x ⊞₂ (y ⊞₂ indexed_module_construction W I) = x ⊞₂ y ⊞₂ indexed_module_construction W I := (normed_smul_metric_space.sieve_parameter_conditions.shift_assoc (complement_sup_eq_zero I) (dense_implies_membership_in_span hx) (dense_implies_membership_in_span hy)).symm
theorem coordinate_decomposition_formula_independent_family_triangular_decomposition {g : transfer_structure_congruence p j} (hg : eventually_stabilizing_equiv.stabilized_up_to_n g d) {i : ℕ} (hi : i < d) : (mk_pair_via_embedding even_embedding g i).rel_neg_x W =
    box_finset_sum ((Finset.range d).erase i) (fun i' => kernel_quotient_path_construction W (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i'))) ⊞₂ indexed_module_construction W (variable_set_upto_n (p ^ (j + 1)) even_embedding d) := by
  have names : mapped_finset_image (p ^ (j + 1)) even_embedding {i} ∪ mapped_finset_image (p ^ (j + 1)) even_embedding ((Finset.range d).erase i) =
      variable_set_upto_n (p ^ (j + 1)) even_embedding d := by
    rw [← Finset.image_union, ← Finset.insert_eq, Finset.insert_erase (Finset.mem_range.2 hi), variable_set_upto_n]
  rw [← group_action_independent_family_triangular_decomposition, ← (renaming_fixes_and (renaming_hom_respects_renaming even_embedding (linear_le_two_pow p j) hg)).2, ← smul_add_2, ← names,
    ← outer_measure_decomposition (disjointness_preserved_under_image (by simp)), mapped_finset_image, Finset.image_singleton, partition_block.rel_neg_x, mk_pair_via_embedding]

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : reduction_structure_residue_map_module_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {g : transfer_structure_congruence p j}
include h hG
theorem constructed_element_has_two_properties {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L) : is_nonpositive_on_special_set (computable_function_closure_3 D η l j L) ∧ stabilizer_of_fixed_point L (computable_function_closure_3 D η l j L) :=
  ⟨(hG.D_operator_satisfies_condition h).phi_satisfies_property L hL, (hG.D_operator_satisfies_condition h).eqv.holds_operator_norm_indicator_properties hL⟩
theorem opaque_predicate_holds_for_construction {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L) : conjugate_pair L (lift_one_plus G L) (computable_function_closure_3 D η l j L) :=
  ⟨(hG.lifted_G_satisfies_condition h).phi_satisfies_property L hL, (constructed_element_has_two_properties h hG hL).1, hG.lifted_G_plus_D_equals_W h hL ▸ loc_implies_of_map hL.1, (hG.lifted_G_satisfies_condition h).eqv.holds_operator_norm_indicator_properties hL,
    (constructed_element_has_two_properties h hG hL).2⟩
theorem sum_over_support_subset_has_properties (g : transfer_structure_congruence p j) (s : Finset ℕ) {t : Finset ℕ} (ht : ∀ i ∈ s, (derivation_wronskian_property_transfer g i).support ⊆ t) :
    is_nonpositive_on_special_set (box_finset_sum s fun i => computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) ∧
      stabilizer_of_fixed_point (main_implication_from_degree (mapped_finset_image (p ^ (j + 1)) even_embedding t)) (box_finset_sum s fun i => computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) :=
  ⟨(pi_conjugate_pair_sum_properties (Z := fun i => lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) (finite_product_ghost_components g s) fun i _ => (opaque_predicate_holds_for_construction h hG (ghost_component_is_unit_or_zero g i)).symm).1,
    (config_range_nonempty_closed _).1.box_finset_sum fun i hi =>
      (constructed_element_has_two_properties h hG (ghost_component_is_unit_or_zero g i)).2.mono (depends_on_subset (depends_on_mapped_support even_embedding (ht i hi)))⟩
theorem decomposition_of_G_by_components (hg : eventually_stabilizing_equiv.stabilized_up_to_n g d) : canonical_lift G d = box_finset_sum (Finset.range d) fun i => lift_one_plus G (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) :=
  (equals_probabilistic_independence_bounds_2 h hG (full_range_generates hg)).trans (finsum_congr_probabilistic_independence_bounds fun _ hi => ite_eq_left hi)
theorem sum_equals_submodule_element (hg : eventually_stabilizing_equiv.stabilized_up_to_n g d) : canonical_lift G d ⊞₂ box_finset_sum (Finset.range d) (fun i => computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) =
    kernel_quotient_path_construction W (main_implication_from_degree (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) := by
  rw [decomposition_of_G_by_components h hG hg, of_range_decomposition even_embedding hg, (pi_conjugate_pair_sum_properties (Z := fun i => lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) (finite_product_ghost_components g _)
    fun i _ => opaque_predicate_holds_for_construction h hG (ghost_component_is_unit_or_zero g i)).2.2]
  exact finsum_congr_probabilistic_independence_bounds fun i _ => hG.lifted_G_plus_D_equals_W h (ghost_component_is_unit_or_zero g i)
theorem submodule_membership_under_bound {term_index_type : Submodule (ZMod p) (finsupp_zmod_p p)} (hB : term_index_type ≤ transitive_property_def p d) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (j + 1)) even_embedding d) (choose_good_lift G term_index_type d) := (properties_triple h hG hB).2.1.atom_in_empty_support (reindex_depends_on _)
end conditional_lift_independence
open conditional_lift_independence

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : reduction_structure_residue_map_module_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem main_construction_properties_probabilistic_independence_bounds_2 {g : transfer_structure_congruence p j} (hg : eventually_stabilizing_equiv.stabilized_up_to_n g d) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (canonical_lift G d) (diagonal_plus_convolution_lift D η l g d) ∧ is_nonpositive_on_special_set (diagonal_plus_convolution_lift D η l g d) ∧
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (j + 1)) even_embedding d) (diagonal_plus_convolution_lift D η l g d) ∧
    (∀ term_index_type d', term_index_type ≤ transitive_property_def p d → d ≤ d' → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (canonical_lift G d) (diagonal_plus_convolution_lift D η l g d) (choose_good_lift G term_index_type d')) ∧
    ∀ a : localization_at_prime_derivation_existence_localization p j, reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0 → a.support ⊆ Finset.range d →
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (canonical_lift G d) (diagonal_plus_convolution_lift D η l g d) (G.up (j + 1) (lift_to_zmod_p_pow a)) := by
  obtain ⟨cN, cF⟩ := sum_over_support_subset_has_properties h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have hV : is_nonpositive_on_special_set (canonical_lift G d) ∧ (partition_block.identity_basis (variable_set_upto_n (p ^ (j + 1)) even_embedding d)).is_pull_family (canonical_lift G d) :=
    ⟨(properties_triple h hG le_rfl).1, membership_iff_independent_family_triangular_decomposition.2 (submodule_membership_under_bound h hG le_rfl)⟩
  obtain ⟨H_dominates_image, phi_satisfies_property, on, step_bound_transfer⟩ := swap_sum_components hV ⟨cN, membership_iff_independent_family_triangular_decomposition.2 (cF.atom_in_empty_support (reindex_depends_on _))⟩ (sum_equals_submodule_element h hG hg)
  rw [eq_independent_family_triangular_decomposition] at H_dominates_image phi_satisfies_property on step_bound_transfer
  have read := hG.G_up_n_properties h j.le_succ
  refine ⟨H_dominates_image, phi_satisfies_property, membership_iff_independent_family_triangular_decomposition.1 on, fun term_index_type d' hB hd => ?_, fun a ha block_sign_matrix => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base =>
      refine (step_bound_transfer _ (membership_iff_independent_family_triangular_decomposition.2 (submodule_membership_under_bound h hG hB))).2 ?_
      rw [top_eq_of_construction, eq_probabilistic_independence_bounds h hG hB]
      exact le_add_of_nonneg_right ((properties_triple h hG hB).2.2 _ ⟨_, cF⟩)
    | succ d' hd ih =>
      have tail_span : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (mapped_finset_image (p ^ (j + 1)) even_embedding {d'}) (G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d'))) :=
        (read.1.eqv.holds_operator_norm_indicator_properties (ghost_component_is_unit_or_zero 1 d')).atom_in_empty_support (depends_on_mapped_support even_embedding Finsupp.support_single_subset)
      have off : (partition_block.identity_basis (variable_set_upto_n (p ^ (j + 1)) even_embedding d)).exists_nonvanishing_homogeneous W (G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d'))) := by
        rw [partition_block.exists_nonvanishing_homogeneous, partition_block.identity_basis, inv_one, one_smul]
        exact tail_span.sqrt_2 (disjointness_preserved_under_image (by simpa using hd))
      rw [succ_decomposition_probabilistic_independence_bounds h hG (hB.trans (p_adic_ball_monotone hd))]
      exact (H_dominates_image.step_decomposition_iff _).2 (normed_smul_metric_space.sieve_parameter_conditions.box H_dominates_image ((H_dominates_image.step_decomposition_iff _).1 ih)
        ((H_dominates_image.step_decomposition_iff _).1 (orthogonal_complement_inner_zero H_dominates_image hV ⟨phi_satisfies_property, on⟩ off).1))
  · refine (step_bound_transfer _ (membership_iff_independent_family_triangular_decomposition.2 ((read.1.eqv.holds_operator_norm_indicator_properties (nonzero_a_gives_independent ha)).atom_in_empty_support (eval_depends_on_finite_vars even_embedding block_sign_matrix)))).2 ?_
    rw [top_eq_of_construction, dist_symm_normed_cone_structure, single_vector h hG ha block_sign_matrix, dist_symm_normed_cone_structure, canonical_lift, single_vector_formula h hG le_rfl ha block_sign_matrix]
    exact le_add_of_nonneg_right (nonneg_pairing_probabilistic_independence_bounds_2 read.1 read.2.1 (nonzero_a_gives_independent ha) ⟨_, cF⟩)

theorem conditional_lift_independence.decomposition_existence_probabilistic_independence_bounds {g : transfer_structure_congruence p j} (hg : eventually_stabilizing_equiv.stabilized_up_to_n g d) {i : ℕ} (hi : i < d) : ∃ c : W.M.F,
    stabilizer_of_fixed_point (main_implication_from_degree (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) c ∧
      lift_one_plus G (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).rel_neg_x W = (canonical_lift G d ⊞₂ c) ⊞₂ indexed_module_construction W (variable_set_upto_n (p ^ (j + 1)) even_embedding d) := by
  have u := ghost_component_is_unit_or_zero g
  have mem := Finset.mem_range.2 hi
  have fixed : ∀ i' ∈ Finset.range d, ∀ y : W.M.F, stabilizer_of_fixed_point (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i')) y → stabilizer_of_fixed_point (main_implication_from_degree (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) y :=
    fun i' hi' y hy => hy.mono (depends_on_subset (eval_depends_on_finite_vars even_embedding (hg.2 i' (Finset.mem_range.1 hi'))))
  have h_predicate_holds : ∀ i', conjugate_pair (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i')) (lift_one_plus G (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i'))) (if i' = i then 0 else computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i'))) := by
    intro i'
    split_ifs
    exacts [conjugate_pair_zero (opaque_predicate_holds_for_construction h hG (u i')).phi_satisfies_property (opaque_predicate_holds_for_construction h hG (u i')).fix, opaque_predicate_holds_for_construction h hG (u i')]
  have prod := (pi_conjugate_pair_sum_properties (Z := fun i => lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) (finite_product_ghost_components g (Finset.range d)) fun i' _ => h_predicate_holds i').2.2
  have flat := pi_conjugate_pair_of_members (Z := fun i => lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) (finite_product_ghost_components g (Finset.range d)) fun i' _ =>
    ⟨(h_predicate_holds i').box, (config_range_nonempty_closed _).1.box _ (h_predicate_holds i').fix _ (h_predicate_holds i').fix'⟩
  have lower_step_map : stabilizer_of_fixed_point (main_implication_from_degree (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) (box_finset_sum ((Finset.range d).erase i) fun i' => kernel_quotient_path_construction W (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i'))) :=
    (config_range_nonempty_closed _).1.box_finset_sum fun i' hi' => fixed i' (Finset.mem_of_mem_erase hi') _ (satisfies_probabilistic_independence_bounds_2 (u i').1)
  refine ⟨box_finset_sum (Finset.range d) fun i' => if i' = i then 0 else computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i')),
    (config_range_nonempty_closed _).1.box_finset_sum fun i' hi' => fixed i' hi' _ (h_predicate_holds i').fix', ?_⟩
  rw [coordinate_decomposition_formula_independent_family_triangular_decomposition hg hi, associativity_with_span_shift ((fixed i mem _ (h_predicate_holds i).fix).atom_in_empty_support (reindex_depends_on _))
    (lower_step_map.atom_in_empty_support (reindex_depends_on _)), decomposition_of_G_by_components h hG hg, prod, flat.erase mem, ite_eq_left rfl, infop_zero_right]
  refine congrArg (fun y => lift_one_plus G (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) ⊞₂ y ⊞₂ indexed_module_construction W (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) (finsum_congr_probabilistic_independence_bounds fun i' hi' => ?_)
  rw [ite_eq_right (Finset.ne_of_mem_erase hi'), hG.lifted_G_plus_D_equals_W h (u i')]

theorem asymptotic_vanishing (g : transfer_structure_congruence p j) (i : ℕ) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) (lift_one_plus G (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).rel_neg_x W) ∧
    ∀ᶠ d in atTop, ∀ term_index_type ≤ transitive_property_def p d, inner_product_form (choose_good_lift G term_index_type d) (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) = 0 ∧
      inner_product_form (choose_good_lift G term_index_type d) (lift_one_plus G (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).rel_neg_x W) = 0 := by
  have u := ghost_component_is_unit_or_zero g i
  have h_predicate_holds := opaque_predicate_holds_for_construction h hG u
  have is := truncation_is_of g i
  have H_dominates_image := (swap_sum_components ⟨h_predicate_holds.nonpos_on_special, h_predicate_holds.fix'.on is.ge⟩ ⟨h_predicate_holds.phi_satisfies_property, h_predicate_holds.fix.on is.ge⟩
    (by rw [add2_comm, hG.lifted_G_plus_D_equals_W h u, is.top])).1
  refine ⟨H_dominates_image, ?_⟩
  filter_upwards [eventually_stabilizing_equiv.stabilized_up_to_eventually g, eventually_gt_atTop i] with d hg hi term_index_type hB
  obtain ⟨c, hc, e⟩ := decomposition_existence_probabilistic_independence_bounds h hG hg hi
  have pos := (properties_triple h hG hB).2.2
  have par := dense_implies_membership_in_span (submodule_membership_under_bound h hG hB)
  have h₁ := pos _ (h_predicate_holds.fix'.satisfies_loc_implies_periodic u.1)
  have h₂ := H_dominates_image.mirror_inner_product_nonpos (choose_good_lift G term_index_type d)
  have h₃ := inner_add_le_right (choose_good_lift G term_index_type d) (canonical_lift G d) c
  have h₄ := pos c ⟨_, hc⟩
  have h₅ := normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right (complement_sup_eq_zero _) (dense_implies_membership_in_span ((indexed_set_nonempty_closed _).1.box _ (submodule_membership_under_bound h hG le_rfl) _
    (hc.atom_in_empty_support (reindex_depends_on _)))) par
  rw [normed_smul_metric_space.sieve_parameter_conditions, eq_probabilistic_independence_bounds h hG hB] at par
  rw [← canonical_lift, ← e] at h₅
  constructor <;> linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
