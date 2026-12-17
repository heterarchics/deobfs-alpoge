module

public import Proofs.digit_lift_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (neg_2)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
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

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

namespace conditional_lift_independence
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence

private def module_element_construction (D : dense_data_structure W) (η l : ℝ) (G : divisibility_structure W j) (g : transfer_structure_congruence p j) (i : ℕ) (t : Finset ℕ) :
    W.M.F :=
  (span_of_finset_pairwise t (fun a => scaled_y0 G (a ≠ i) (lift_to_zmod_p_pow (apply_group_element_at_index g a))) ⊞₂ span_of_finset_pairwise t fun a => has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index 1 a))) ⊞₂
    indexed_module_construction W (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding t)

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j}
  (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {g : transfer_structure_congruence p j} {i : ℕ} {t : Finset ℕ}

include h hG

private theorem support_inclusion_pair (hi : i ∈ t) (hsupp : ∀ m, (apply_group_element_at_index g m).support ⊆ {m, i}) :
    stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding t)) (span_of_finset_pairwise t fun m => scaled_y0 G (m ≠ i) (lift_to_zmod_p_pow (apply_group_element_at_index g m))) ∧
      stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding t)) (span_of_finset_pairwise t fun m => has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) m))) :=
  ⟨(constructed_family_independence_and_support h hG g t (fun m => m ≠ i) fun m hm =>
      (hsupp m).trans (Finset.insert_subset hm (Finset.singleton_subset_iff.2 hi))).2,
    (sum_support_subset_properties h hG (1 : transfer_structure_congruence p j) t (t := t) fun m hm =>
      Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)).2⟩

private theorem construction_invariance_outside_support (hi : i ∈ t) (hsupp : ∀ m, (apply_group_element_at_index g m).support ⊆ {m, i}) {a : ℕ}
    (ha : a ∉ t) (hfr : apply_group_element_at_index g a = single_finsupp_probabilistic_independence_bounds a) : module_element_construction D η l G g i (insert a t) = module_element_construction D η l G g i t := by
  have hai : a ≠ i := fun e => ha (e ▸ hi)
  obtain ⟨h_agreement, h_deriv_range⟩ := support_inclusion_pair h hG hi hsupp
  have h_all_in_k0 : proper_analytic_action_data (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p j)) := by simpa [apply_group_element_at_index] using composed_map_independence (1 : transfer_structure_congruence p j) a
  have h_kernel_bound_4 : gamma_condition W (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p j)) = gamma_condition W (coordinate_projection_probabilistic_independence_bounds {trace_JAJA (p ^ (j + 1)) (even_embedding a)}) := by
    have e := top_eq_shifted_closure (W := W) even_embedding (1 : transfer_structure_congruence p j) a
    rwa [show mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) a = partition_block.image_finset_under_embedding_dense_module_evaluation {trace_JAJA (p ^ (j + 1)) (even_embedding a)} by
      unfold mk_pair_via_embedding partition_block.image_finset_under_embedding_dense_module_evaluation; rw [map_one], top_of_construction_eq, eq_comm] at e
  have hdis : Disjoint (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding t) {trace_JAJA (p ^ (j + 1)) (even_embedding a)} := by
    rw [Finset.disjoint_singleton_right, image_finset_under_embedding_independent_family_triangular_decomposition, Finset.mem_image]
    rintro ⟨m, hm, e⟩
    exact ha ((even_embedding.injective (by simpa [trace_JAJA] using congrArg Prod.snd e) : m = a) ▸ hm)
  have hsub : image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding t ⊆ image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding (insert a t) :=
    Finset.image_subset_image (Finset.subset_insert a t)
  have hf := hG.transform_G_has_property h
  unfold module_element_construction
  rw [(of_composition_independent_family_triangular_decomposition h hG g (insert a t) (fun m => m ≠ i)).finprod_insert ha, conditional_lift_true_eq_keep G hai, hfr,
    (independent_family_measure_property (independence_of_family_from_finset (1 : transfer_structure_congruence p j) (insert a t))
      fun m _ => exists_good_element_independent_family_triangular_decomposition h hG (composed_map_independence 1 m)).finprod_insert ha, show apply_group_element_at_index (1 : transfer_structure_congruence p j) a = single_finsupp_probabilistic_independence_bounds a from rfl,
    I_decomposition hdis,
    show image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding t ∪ {trace_JAJA (p ^ (j + 1)) (even_embedding a)} = image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding (insert a t) by
      rw [image_finset_under_embedding_independent_family_triangular_decomposition, image_finset_under_embedding_independent_family_triangular_decomposition, Finset.image_insert, Finset.union_comm, ← Finset.insert_eq],
    assoc_lift_add ((indexed_fixed_set_nonempty_closed _).1.box _ ((h_agreement.indep_implies_determined (depends_on_projection _)).mono hsub) _
      ((h_deriv_range.indep_implies_determined (depends_on_projection _)).mono hsub)) (by
      rw [← h_kernel_bound_4]
      exact (constant_map_is_equimeasurable.eqv.span_implies h_all_in_k0).indep_implies_determined (depends_on_support_subset even_embedding (Finsupp.support_single_subset.trans
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a t)))))]
  congr 1
  rw [(pythagorean_indep_families (indep_construction_elements ha) (hf.valid_implies_well_formed _ h_all_in_k0) (exists_good_element_independent_family_triangular_decomposition h hG h_all_in_k0).1
      (by rw [hG.transform_G_decomposition h h_all_in_k0]; exact constant_map_is_equimeasurable.valid_implies_well_formed _ h_all_in_k0)
      (hf.eqv.span_implies h_all_in_k0) (exists_good_element_independent_family_triangular_decomposition h hG h_all_in_k0).2 h_agreement h_deriv_range).2.2, hG.transform_G_decomposition h h_all_in_k0, h_kernel_bound_4, op_commutativity]

private theorem construction_invariance_disjoint_union (hi : i ∈ t) (hsupp : ∀ m, (apply_group_element_at_index g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, apply_group_element_at_index g m = single_finsupp_probabilistic_independence_bounds m) (u : Finset ℕ) (hu : Disjoint u t) :
    module_element_construction D η l G g i (t ∪ u) = module_element_construction D η l G g i t := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a u ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hu (Finset.mem_insert_self a u)
    rw [Finset.union_insert, construction_invariance_outside_support h hG (Finset.mem_union_left u hi) hsupp
      (fun hm => (Finset.mem_union.1 hm).elim hat ha) (hoff a hat),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a u) hu)]

private theorem construction_equals_kernel_map {φ : complex_structure_matrix p} (hi : i ∈ t) (hsupp : ∀ m, (apply_group_element_at_index g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, apply_group_element_at_index g m = single_finsupp_probabilistic_independence_bounds m)
    (block_sign_matrix : ∀ d, t ⊆ Finset.range d →
      good_pair_condition_probabilistic_independence_bounds_4 g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ local_data_structure_p_adic_valuation_galois_2 p d))
    {d : ℕ} (ht : t ⊆ Finset.range d) : kernel_constrained_mf D η l G 1 φ d = module_element_construction D η l G g i t := by
  have hz : select_good_mf G (LinearMap.ker φ ⊓ local_data_structure_p_adic_valuation_galois_2 p d) d =
      span_of_finset_pairwise (Finset.range d) fun a => scaled_y0 G (a ≠ i) (lift_to_zmod_p_pow (apply_group_element_at_index g a)) := by
    rw [equals_probabilistic_independence_bounds_3 h hG (block_sign_matrix d ht), product_expansion_via_conditional_lift]
    refine finite_sum_congruence_scaled_grid_lattice_3 fun m hm => ?_
    by_cases e : m = i
    · rw [conditional_lift_false_eq_up G (by simp [e]), conditional_lift_false_eq_up G (by simp [e])]
    · rw [conditional_lift_true_eq_keep G (Finset.mem_erase.2 ⟨e, hm⟩), conditional_lift_true_eq_keep G e]
  have hy : kernel_constrained_mf D η l G 1 φ d = module_element_construction D η l G g i (Finset.range d) := by
    show select_good_mf G _ d ⊞₂ (_ ⊞₂ _) = _
    rw [assoc_lift_add (submodule_in_support h hG inf_le_right)
      ((support_inclusion_pair h hG (ht hi) hsupp).2.indep_implies_determined (depends_on_projection _)), hz]
    rfl
  rw [hy, ← Finset.union_sdiff_of_subset ht, construction_invariance_disjoint_union h hG hi hsupp hoff _ Finset.sdiff_disjoint]

end conditional_lift_independence

open conditional_lift_independence

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j}
  (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {d : ℕ}

include h hG

variable {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ)

include hφ

theorem vanishing_single_implies_eq (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) :
    eventually_vanishing_lift D η l G φ = kernel_constrained_mf D η l G 1 φ d := by
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, block_sign_matrix⟩ := good_map_kernel_decomposition (j := j) hφ
  have key : ∀ e, (∀ i, e ≤ i → φ (Finsupp.single i 1) = 0) →
      kernel_constrained_mf D η l G 1 φ e = module_element_construction D η l G g i t := fun e he => construction_equals_kernel_map h hG hi hsupp hoff block_sign_matrix
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (he m hle))
  have hex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [eventually_vanishing_lift, dite_eq_left_of_eq_true (eq_true hex), key _ hex.choose_spec, key d hd]

theorem support_and_finset_coverage : is_nonpositive_on_special_set (eventually_vanishing_lift D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (s.image fun i => trace_JAJA (p ^ (j + 1)) (even_embedding i)) (eventually_vanishing_lift D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, block_sign_matrix⟩ := good_map_kernel_decomposition (j := j) hφ
  have htd : t ⊆ Finset.range d :=
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (hd m hle))
  rw [vanishing_single_implies_eq h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · have boolean_component_weight := main_construction_properties_probabilistic_independence_bounds_3 h hG (is_rational_identity d : eventually_identity_linear_equiv_subgroup.monotone_predicate_le (1 : transfer_structure_congruence p j) d)
    have hK : LinearMap.ker φ ⊓ local_data_structure_p_adic_valuation_galois_2 p d ≤ local_data_structure_p_adic_valuation_galois_2 p d := inf_le_right
    have := (normed_add_smul_orthogonal_both boolean_component_weight.1 ⟨(independence_support_nonneg h hG le_rfl).1, _, submodule_in_support h hG le_rfl⟩
      ⟨boolean_component_weight.2.1, _, boolean_component_weight.2.2.1⟩ (independence_support_nonneg h hG hK).1 (boolean_component_weight.2.2.2.1 _ d hK le_rfl) 1).2
    rwa [one_smul] at this
  · obtain ⟨h_agreement, h_deriv_range⟩ := conditional_lift_independence.support_inclusion_pair h hG hi hsupp
    have hc := (indexed_fixed_set_nonempty_closed (X := W.M.F) (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding t)).1
    rw [construction_equals_kernel_map h hG hi hsupp hoff block_sign_matrix htd]
    exact (hc.box _ (hc.box _ (h_agreement.indep_implies_determined (depends_on_projection _)) _ (h_deriv_range.indep_implies_determined (depends_on_projection _))) _
      (dense_module_embedding.indexed_family_in_target_set _)).mono
      (Finset.image_subset_image fun m hm => not_not.1 fun hms => (ht m).1 hm (hs m hms))

theorem eventually_zero_at_top : ∀ᶠ d in atTop, fin_sum_inclusion (mf_truncation G d) (eventually_vanishing_lift D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [vanishing_single_implies_eq h hG hφ fun i hi => hd₀ i (hd.trans hi)]
  have boolean_component_weight := main_construction_properties_probabilistic_independence_bounds_3 h hG (is_rational_identity d : eventually_identity_linear_equiv_subgroup.monotone_predicate_le (1 : transfer_structure_congruence p j) d)
  have gen_ratio_in_v : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (canonical_truncated_mf G d) (shifted_mf_with_correction D η l (1 : transfer_structure_congruence p j) d) (mf_truncation G d) := by
    rw [← bottom_equals h hG]; exact boolean_component_weight.2.2.2.1 ⊥ d bot_le le_rfl
  have hp := boolean_component_weight.1.witness_equivalence_under_condition.1 gen_ratio_in_v
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at hp
  show fin_sum_inclusion (mf_truncation G d) (select_good_mf G _ d ⊞₂ shifted_mf_with_correction D η l (1 : transfer_structure_congruence p j) d) = 0
  rw [boolean_component_weight.1.symm.additive_pairing (boolean_component_weight.2.2.2.1 _ d inf_le_right le_rfl).symm gen_ratio_in_v.symm, ← hp, canonical_truncated_mf, ← bottom_equals h hG,
    (pairing_and_lattice_formula h hG bot_le inf_le_right).1, (pairing_and_lattice_formula h hG bot_le le_rfl).1, bot_inf_eq, bot_inf_eq]

omit hφ in
theorem lapply_decomposition (i : ℕ) : eventually_vanishing_lift D η l G (Finsupp.lapply i) =
    G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds i)) ⊞₂ (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W) := by
  have hφ : is_nonzero_vanishing_eventually p (Finsupp.lapply i : complex_structure_matrix p) :=
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
      eventually_atTop.2 ⟨i + 1, fun n hn => by simp [e, show n ≠ i by omega]⟩⟩
  obtain ⟨g, i', t, hi', ht, hoff, hfr, hsupp, block_sign_matrix⟩ := good_map_kernel_decomposition (j := j) hφ
  obtain rfl : t = {i} := by
    ext m; rw [ht m, Finset.mem_singleton]; simp [Finsupp.single_apply, eq_comm]
  obtain rfl : i = i' := (Finset.mem_singleton.1 hi').symm
  rw [vanishing_single_implies_eq h hG hφ (d := i + 1) fun n hn => by simp [show n ≠ i by omega],
    construction_equals_kernel_map h hG hi' hsupp hoff block_sign_matrix
      (Finset.singleton_subset_iff.2 (Finset.self_mem_range_succ i))]
  have hU : proper_analytic_action_data (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p j)) := by simpa [apply_group_element_at_index] using composed_map_independence (1 : transfer_structure_congruence p j) i
  have not_indep_x : DependsOn (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p j)) (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding {i} : Set pair_index_type_entropy_decomposition_determinant) :=
    depends_on_support_subset even_embedding Finsupp.support_single_subset
  rw [show (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W = indexed_module_construction W (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding {i}) by
      rw [partition_block.neg_2, mk_pair_via_embedding, map_one, one_smul, image_finset_under_embedding_independent_family_triangular_decomposition, Finset.image_singleton],
    assoc_lift_add ((hG.G_up_properties h j.le_succ).1.eqv.span_implies hU |>.indep_implies_determined not_indep_x)
      ((exists_good_element_independent_family_triangular_decomposition h hG hU).2.indep_implies_determined not_indep_x),
    module_element_construction, finprod_singleton, finprod_singleton, conditional_lift_false_eq_up G (not_not.2 rfl), hfr]
  rfl

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
