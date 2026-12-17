module

public import Proofs.sum_map_equivariance

import Proofs.agreement_on_index_sets

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

def dual_element_construction (ι : ℕ ↪ ℕ) (i : ℕ) (φ : witt_vector_height_bounds p) : product_finite_type → ({d : finsupp_zmod_p p // support_bounded_by_range_probabilistic_independence_bounds_3 p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => submodule_x p ι d.1 ω

namespace dense_module_embedding

private theorem depends_on_implies_span_membership {Γ : Type} {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant}
    (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (kernel_quotient_path_construction W Z) :=
  stabilizer_of_coloring.indep_implies_determined (W_Z_satisfies_predicate ⟨I, one_point_weighted_sum_probabilistic_independence_bounds⟩) one_point_weighted_sum_probabilistic_independence_bounds

theorem prime_at_least_two : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem span_decomposition_disjoint [W.IsDense] {Γ : Type} {Z : product_finite_type → Γ} {I J : Finset pair_index_type_entropy_decomposition_determinant}
    (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (hd : Disjoint I J) :
    kernel_quotient_path_construction W (shifted_pair Z (coordinate_projection_probabilistic_independence_bounds J)) ⊞₂ indexed_module_construction W (I ∪ J) = kernel_quotient_path_construction W Z ⊞₂ indexed_module_construction W I := by
  have h_bilinear_action := (depends_on_iff_ker_partition.2 le_rfl : DependsOn (coordinate_projection_probabilistic_independence_bounds J) (J : Set pair_index_type_entropy_decomposition_determinant))
  rw [(indep_pair_map_add_and_orthogonal (indep_of_disjoint_index_sets one_point_weighted_sum_probabilistic_independence_bounds h_bilinear_action hd)).1, I_decomposition hd]
  exact step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.indep_add_assoc (pairing_holds (W := W) (I ∪ J)).symm
    (depends_on_implies_span_membership (one_point_weighted_sum_probabilistic_independence_bounds.mono (Finset.coe_subset.2 Finset.subset_union_left))).transitive_via.symm
    (depends_on_implies_span_membership (h_bilinear_action.mono (Finset.coe_subset.2 Finset.subset_union_right))).transitive_via.symm

theorem renaming_fixes_set {g : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I) : g • indexed_module_construction W I = indexed_module_construction W I :=
  (partition_block.congr_block_move_decomposition_3 (B := ⟨g, I⟩) (B' := partition_block.identity_basis I) hg.renaming_fixes_support_sets.2).trans (one_smul _ _)

variable (ι : ℕ ↪ ℕ)

def identity_basis (p : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset pair_index_type_entropy_decomposition_determinant := s.image fun l => index_split p (ι l)

def eval_family_on_support (S : Set (finsupp_zmod_p p)) : product_finite_type → (S → ZMod p) := fun ω d => submodule_x p ι d.1 ω

def hyp (s : Finset ℕ) (φ : witt_vector_height_bounds p) : Set (finsupp_zmod_p p) := {d | d.support ⊆ s ∧ φ d = 0}

def bounded_support_step (s : Finset ℕ) (φ : witt_vector_height_bounds p) : Prop := ∀ l ∉ s, φ (Finsupp.single l 1) = 0

def build_module_element (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (ι : ℕ ↪ ℕ) (s : Finset ℕ) (φ : witt_vector_height_bounds p) : W.M.F :=
  kernel_quotient_path_construction W (eval_family_on_support ι (hyp s φ)) ⊞₂ indexed_module_construction W (identity_basis p ι s)

theorem vanishes_outside_range_iff_dense_module_evaluation_3 {i : ℕ} {φ : witt_vector_height_bounds p} :
    bounded_support_step (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by
  simp only [bounded_support_step, Finset.mem_range, not_lt]

omit [Fact p.Prime] in
theorem image_finset_union (s t : Finset ℕ) : identity_basis p ι (s ∪ t) = identity_basis p ι s ∪ identity_basis p ι t :=
  Finset.image_union s t

omit [Fact p.Prime] in
theorem image_finset_disjoint {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (identity_basis p ι s) (identity_basis p ι t) :=
  (Finset.disjoint_image fun _ _ hab => ι.injective (congrArg Prod.snd hab)).2 h

theorem term_sum_decomposition (d : finsupp_zmod_p p) (ω : product_finite_type) :
    submodule_x p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => crt_push_filter p (ι l) ω) d := rfl

theorem eval_eq_iff_pointwise_eq {l : ℕ} {ω ω' : product_finite_type} :
    crt_push_filter p l ω = crt_push_filter p l ω' ↔ ω (index_split p l) = ω' (index_split p l) := by
  have hs : class_with_size_at_least_two.size (index_split p l) = p := show p - 2 + 2 = p from Nat.sub_add_cancel prime_at_least_two
  unfold crt_push_filter
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω (index_split p l)).isLt hs),
    Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω' (index_split p l)).isLt hs), Fin.val_inj]

theorem eval_family_eq_iff_pointwise {s : Finset ℕ} {ω ω' : product_finite_type} :
    coordinate_projection_probabilistic_independence_bounds (identity_basis p ι s) ω = coordinate_projection_probabilistic_independence_bounds (identity_basis p ι s) ω' ↔ ∀ l ∈ s, crt_push_filter p (ι l) ω = crt_push_filter p (ι l) ω' := by
  refine ⟨fun h l hl => eval_eq_iff_pointwise_eq.2 (congrFun h ⟨_, Finset.mem_image_of_mem _ hl⟩), fun h => ?_⟩
  funext ⟨n, hn⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  exact eval_eq_iff_pointwise_eq.1 (h l hl)

variable {ι}

theorem eval_eq_of_support_agreement {d : finsupp_zmod_p p} {ω ω' : product_finite_type}
    (h : ∀ l ∈ d.support, crt_push_filter p (ι l) ω = crt_push_filter p (ι l) ω') : submodule_x p ι d ω = submodule_x p ι d ω' :=
  Finsupp.sum_congr fun l hl => by rw [h l hl]

theorem depends_on_image_of_support_subset {d : finsupp_zmod_p p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (submodule_x p ι d) (identity_basis p ι s : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ h' => eval_eq_of_support_agreement fun _ hl =>
  eval_eq_iff_pointwise_eq.2 (h' _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl))))

theorem eval_is_local (d : finsupp_zmod_p p) : Loc (submodule_x p ι d) := ⟨_, depends_on_image_of_support_subset (subset_refl _)⟩

theorem hyp_depends_on_image (s : Finset ℕ) (φ : witt_vector_height_bounds p) :
    DependsOn (eval_family_on_support ι (hyp s φ)) (identity_basis p ι s : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ h => funext fun d => depends_on_image_of_support_subset d.2.1 h

theorem eval_agrees_on_span {S : Set (finsupp_zmod_p p)} {ω ω' : product_finite_type} (h : ∀ d ∈ S, submodule_x p ι d ω = submodule_x p ι d ω')
    {d : finsupp_zmod_p p} (hd : d ∈ Submodule.span (ZMod p) S) : submodule_x p ι d ω = submodule_x p ι d ω' := by
  rw [term_sum_decomposition, term_sum_decomposition]
  exact LinearMap.eqOn_span' (fun x hx => by rw [← term_sum_decomposition, ← term_sum_decomposition]; exact h x hx) hd

theorem span_singleton_generates_same_image {S : Set (finsupp_zmod_p p)} {d : finsupp_zmod_p p} (hd : d ∈ S)
    (h : S ⊆ Submodule.span (ZMod p) {d}) : kernel_quotient_path_construction W (eval_family_on_support ι S) = kernel_quotient_path_construction W (submodule_x p ι d) :=
  W_eq_of_mutual_equiv (fun _ _ hω => funext fun x => eval_agrees_on_span (S := {d}) (by simpa using hω) (h x.2))
    fun _ _ hω => congrFun hω ⟨d, hd⟩

theorem linear_map_vanishes_on_support {φ : witt_vector_height_bounds p} {d : finsupp_zmod_p p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) :
    φ d = 0 := by
  rw [← Finsupp.sum_single d, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  show φ (Finsupp.single l (d l)) = 0
  rw [← Finsupp.smul_single_one, map_smul, h l hl, _root_.smul_zero]

theorem hyp_union_decomposition_dense_module_evaluation_3 {s t : Finset ℕ} {φ : witt_vector_height_bounds p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    kernel_quotient_path_construction W (eval_family_on_support ι (hyp (s ∪ t) φ)) = kernel_quotient_path_construction W (shifted_pair (eval_family_on_support ι (hyp s φ)) (coordinate_projection_probabilistic_independence_bounds (identity_basis p ι t))) := by
  apply W_eq_of_mutual_equiv
  · intro ω ω' hω
    simp only [shifted_pair, Prod.mk.injEq] at hω
    funext ⟨d, h_divisibility_6, h_mapped_poly_degree⟩
    have hsplit := Finsupp.filter_add_filter_not d (· ∈ s)
    have hd₂ : (d.filter fun l => ¬ l ∈ s).support ⊆ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (h_divisibility_6 hl.1)).resolve_left hl.2
    have hd₁ : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => by rw [Finsupp.support_filter, Finset.mem_filter] at hl; exact hl.2, ?_⟩
      have := congrArg φ hsplit
      rwa [map_add, linear_map_vanishes_on_support fun l hl => h l (hd₂ hl), add_zero, h_mapped_poly_degree] at this
    show submodule_x p ι d ω = submodule_x p ι d ω'
    rw [← hsplit, congrFun (binary_form_additive ι _ _) ω, congrFun (binary_form_additive ι _ _) ω']
    exact congr_arg₂ (· + ·) (congrFun hω.1 ⟨_, hd₁⟩)
      (eval_eq_of_support_agreement fun l hl => (eval_family_eq_iff_pointwise ι).1 hω.2 l (hd₂ hl))
  · intro ω ω' hω
    simp only [shifted_pair, Prod.mk.injEq]
    refine ⟨funext fun ⟨d, hds, h_mapped_poly_degree⟩ => congrFun hω ⟨d, hds.trans Finset.subset_union_left, h_mapped_poly_degree⟩,
      (eval_family_eq_iff_pointwise ι).2 fun l hl => ?_⟩
    have := congrFun hω ⟨_, Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩
    simpa only [eval_family_on_support, eval_single_probabilistic_independence_bounds] using this

theorem group_action_on_construction (g : equiv_relabeling_as_monodromy_matrix) (s : Finset ℕ) (φ : witt_vector_height_bounds p) :
    g • build_module_element W ι s φ = kernel_quotient_path_construction W (loc_action g (eval_family_on_support ι (hyp s φ))) ⊞₂ g • indexed_module_construction W (identity_basis p ι s) := by
  rw [build_module_element, smul_add_distributive, W_equivariance g ⟨_, hyp_depends_on_image s φ⟩]

theorem support_subset_implies_membership {d : finsupp_zmod_p p} {s : Finset ℕ} (h : d.support ⊆ s) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (identity_basis p ι s) (kernel_quotient_path_construction W (submodule_x p ι d)) := depends_on_implies_span_membership (depends_on_image_of_support_subset h)

theorem hyp_image_in_target_set (s : Finset ℕ) (φ : witt_vector_height_bounds p) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (identity_basis p ι s) (kernel_quotient_path_construction W (eval_family_on_support ι (hyp s φ))) := depends_on_implies_span_membership (hyp_depends_on_image s φ)

theorem indexed_family_in_target_set (I : Finset pair_index_type_entropy_decomposition_determinant) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (indexed_module_construction W I) :=
  lifted_element_satisfies_predicate (path_x.map_preserves_support_admissible_path_inner_product le_top)

theorem indexed_family_is_closed (I : Finset pair_index_type_entropy_decomposition_determinant) : is_nonpositive_on_special_set (indexed_module_construction W I) := implies_probabilistic_independence_bounds_5 ⟨I, path_x.map_preserves_support_admissible_path_inner_product le_top⟩

theorem construction_in_target_set (s : Finset ℕ) (φ : witt_vector_height_bounds p) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (identity_basis p ι s) (build_module_element W ι s φ) := by
  intro g I' hg hdis
  rw [build_module_element, smul_add_distributive, hyp_image_in_target_set s φ g I' hg hdis, indexed_family_in_target_set _ g I' hg hdis]

variable [W.IsDense]

theorem construction_is_closed (s : Finset ℕ) (φ : witt_vector_height_bounds p) : is_nonpositive_on_special_set (build_module_element W ι s φ) := by
  set I := identity_basis p ι s
  have hI := (depends_on_iff_ker_partition.2 le_rfl : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant))
  simpa [build_module_element] using (normed_add_smul_orthogonal_both (pairing_holds (W := W) I) ⟨loc_implies_of_construction ⟨I, hI⟩, I, depends_on_implies_span_membership hI⟩
    ⟨indexed_family_is_closed I, I, indexed_family_in_target_set I⟩ (loc_implies_of_construction ⟨_, hyp_depends_on_image s φ⟩)
    (hyp_image_in_target_set s φ).transitive_via 1).2

theorem construction_independent_of_choice {s t : Finset ℕ} {φ : witt_vector_height_bounds p} (hs : bounded_support_step s φ) (ht : bounded_support_step t φ) :
    build_module_element W ι s φ = build_module_element W ι t φ := by
  have key : ∀ {s t : Finset ℕ}, bounded_support_step s φ → build_module_element W ι (s ∪ t) φ = build_module_element W ι s φ := fun hs => by
    rw [← Finset.union_sdiff_self_eq_union, build_module_element, build_module_element,
      hyp_union_decomposition_dense_module_evaluation_3 fun l hl => hs l (Finset.mem_sdiff.1 hl).2, image_finset_union,
      span_decomposition_disjoint (hyp_depends_on_image _ φ) (image_finset_disjoint ι Finset.disjoint_sdiff)]
  rw [← key (t := t) hs, Finset.union_comm, key ht]

end dense_module_embedding

end entropy_decomposition_determinant.probabilistic_independence_bounds
