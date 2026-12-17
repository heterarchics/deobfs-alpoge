module

public import Proofs.torus_fixed_point_action
import Proofs.index_agreement_congruence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

def dual_element_construction (ι : ℕ ↪ ℕ) (i : ℕ) (φ : monic_homogeneous_degree_condition p) : product_finite_type → ({d : finsupp_zmod_p p // support_bounded_by_range_probabilistic_independence_bounds_2 p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => submodule_x p ι d.1 ω

namespace dense_module_embedding
theorem prime_at_least_two : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem dependent_sum_decomposition_dense_module_evaluation [W.IsDense] {Γ : Type} {Z : product_finite_type → Γ} {I J : Finset pair_index_type_entropy_decomposition_determinant} (morphism_evaluation_at_points : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant))
    (hd : Disjoint I J) : kernel_quotient_path_construction W (shifted_pair Z (coordinate_projection_probabilistic_independence_bounds J)) ⊞₂ indexed_module_construction W (I ∪ J) = kernel_quotient_path_construction W Z ⊞₂ indexed_module_construction W I := by
  have left_kernel_of_one_minus_eps : DependsOn (coordinate_projection_probabilistic_independence_bounds J) (J : Set pair_index_type_entropy_decomposition_determinant) := depends_on_iff_ker_containment.2 le_rfl
  have H_dominates_image := measure_outer_measure_finset_relation (W := W) (I ∪ J)
  have par : ∀ {y : W.M.F}, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I ∪ J) y → normed_smul_metric_space.sieve_parameter_conditions (indexed_module_construction W (I ∪ J)) (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I ∪ J))) y := fun hy =>
    sieve_parameter_conditions.symm ((H_dominates_image.step_decomposition_iff _).1 hy.step_bound_transfer)
  rw [(independent_gaussian_additivity (indep_of_disjoint_supports_probabilistic_independence_bounds morphism_evaluation_at_points left_kernel_of_one_minus_eps hd)).1, outer_measure_decomposition hd]
  exact sieve_parameter_conditions.shift_assoc ((add2_comm _ _).trans H_dominates_image)
    (par (((satisfies_probabilistic_independence_bounds_2 ⟨I, morphism_evaluation_at_points⟩).atom_in_empty_support morphism_evaluation_at_points).mono Finset.subset_union_left))
    (par (((satisfies_probabilistic_independence_bounds_2 ⟨J, left_kernel_of_one_minus_eps⟩).atom_in_empty_support left_kernel_of_one_minus_eps).mono Finset.subset_union_right))

theorem renaming_fixes_set {g : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I) : g • indexed_module_construction W I = indexed_module_construction W I :=
  (partition_block.depends_on_block_move_decomposition (B := ⟨g, I⟩) (B' := partition_block.identity_basis I) hg.perm_moves_index_set.2).trans (one_smul _ _)

variable (ι : ℕ ↪ ℕ)
def identity_basis (p : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset pair_index_type_entropy_decomposition_determinant := s.image fun l => index_shift_fn p (ι l)
def eval_finsupp_at_omega (S : Set (finsupp_zmod_p p)) : product_finite_type → (S → ZMod p) := fun ω d => submodule_x p ι d.1 ω
def hyp (s : Finset ℕ) (φ : monic_homogeneous_degree_condition p) : Set (finsupp_zmod_p p) := {d | d.support ⊆ s ∧ φ d = 0}
def bounded_support_step (s : Finset ℕ) (φ : monic_homogeneous_degree_condition p) : Prop := ∀ l ∉ s, φ (Finsupp.single l 1) = 0
def build_module_element (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (ι : ℕ ↪ ℕ) (s : Finset ℕ) (φ : monic_homogeneous_degree_condition p) : W.M.F :=
  kernel_quotient_path_construction W (eval_finsupp_at_omega ι (hyp s φ)) ⊞₂ indexed_module_construction W (identity_basis p ι s)

theorem vanishes_outside_range_iff_dense_module_evaluation_2 {i : ℕ} {φ : monic_homogeneous_degree_condition p} :
    bounded_support_step (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by simp [bounded_support_step]

omit [Fact p.Prime] in
theorem image_union_2 (s t : Finset ℕ) : identity_basis p ι (s ∪ t) = identity_basis p ι s ∪ identity_basis p ι t := Finset.image_union _ _
omit [Fact p.Prime] in
theorem image_disjoint {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (identity_basis p ι s) (identity_basis p ι t) :=
  (Finset.disjoint_image fun _ _ e => ι.injective (congrArg Prod.snd e)).2 h

theorem term_sum_decomposition (d : finsupp_zmod_p p) (ω : product_finite_type) :
    submodule_x p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => single_entry_row p (ι l) ω) d := rfl
theorem eq_iff_eval_eq {l : ℕ} {ω ω' : product_finite_type} : single_entry_row p l ω = single_entry_row p l ω' ↔ ω (index_shift_fn p l) = ω' (index_shift_fn p l) := by
  have h : Setoid.ker (single_entry_row p l) = setoid_ker_on_subset {index_shift_fn p l} := specific_block_is_configuration prime_at_least_two l
  simpa [nonzero_eval_subtype.agrees_on_finset_iff] using Setoid.ext_iff.1 h ω ω'
theorem set_eval_eq_iff {s : Finset ℕ} {ω ω' : product_finite_type} :
    coordinate_projection_probabilistic_independence_bounds (identity_basis p ι s) ω = coordinate_projection_probabilistic_independence_bounds (identity_basis p ι s) ω' ↔ ∀ l ∈ s, single_entry_row p (ι l) ω = single_entry_row p (ι l) ω' := by
  simp only [eq_iff_eval_eq]
  exact nonzero_eval_subtype.agrees_on_finset_iff.trans Finset.forall_mem_image

variable {ι}
theorem eval_eq_on_support {d : finsupp_zmod_p p} {ω ω' : product_finite_type} (h : ∀ l ∈ d.support, single_entry_row p (ι l) ω = single_entry_row p (ι l) ω') :
    submodule_x p ι d ω = submodule_x p ι d ω' := Finsupp.sum_congr fun l hl => by rw [h l hl]
theorem eval_depends_on_support_dense_module_evaluation {d : finsupp_zmod_p p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (submodule_x p ι d) (identity_basis p ι s : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => eval_eq_on_support fun _ hl =>
  eq_iff_eval_eq.2 (e _ (Finset.mem_image_of_mem _ (h hl)))
theorem eval_is_loc (d : finsupp_zmod_p p) : Loc (submodule_x p ι d) := ⟨_, eval_depends_on_support_dense_module_evaluation subset_rfl⟩
theorem hyp_eval_depends_on_vars (s : Finset ℕ) (φ : monic_homogeneous_degree_condition p) : DependsOn (eval_finsupp_at_omega ι (hyp s φ)) (identity_basis p ι s : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ e => funext fun d => eval_depends_on_support_dense_module_evaluation d.2.1 e
theorem eval_eq_on_span {S : Set (finsupp_zmod_p p)} {ω ω' : product_finite_type} (h : ∀ d ∈ S, submodule_x p ι d ω = submodule_x p ι d ω') {d : finsupp_zmod_p p}
    (hd : d ∈ Submodule.span (ZMod p) S) : submodule_x p ι d ω = submodule_x p ι d ω' := by
  simp only [term_sum_decomposition] at h ⊢
  exact LinearMap.eqOn_span h hd
theorem singleton_span_module_eq {S : Set (finsupp_zmod_p p)} {d : finsupp_zmod_p p} (hd : d ∈ S) (h : S ⊆ Submodule.span (ZMod p) {d}) :
    kernel_quotient_path_construction W (eval_finsupp_at_omega ι S) = kernel_quotient_path_construction W (submodule_x p ι d) :=
  invariant_under_mutual_refinement (fun _ _ e => funext fun d' => eval_eq_on_span (by simpa using e) (h d'.2))
    fun _ _ e => congrFun e ⟨d, hd⟩

theorem vanishes_on_support_implies_zero {φ : monic_homogeneous_degree_condition p} {d : finsupp_zmod_p p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) : φ d = 0 := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  beta_reduce
  rw [← Finsupp.smul_single_one, φ.map_smul, h l hl, _root_.smul_zero]

theorem hyp_union_decomposition_dense_module_evaluation_2 {s t : Finset ℕ} {φ : monic_homogeneous_degree_condition p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    kernel_quotient_path_construction W (eval_finsupp_at_omega ι (hyp (s ∪ t) φ)) = kernel_quotient_path_construction W (shifted_pair (eval_finsupp_at_omega ι (hyp s φ)) (coordinate_projection_probabilistic_independence_bounds (identity_basis p ι t))) := by
  refine invariant_under_mutual_refinement (fun ω ω' e => funext fun d => ?_) fun ω ω' e => Prod.ext (funext fun d => ?_) ?_
  · obtain ⟨d, sub, ker⟩ := d
    have tail_span : ∀ l ∈ (d.filter (· ∉ s)).support, l ∈ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (sub hl.1)).resolve_left hl.2
    have sum := d.filter_add_filter_not (· ∈ s)
    have of_target : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
      rwa [← sum, map_add, vanishes_on_support_implies_zero fun l hl => h l (tail_span l hl), add_zero] at ker
    change submodule_x p ι d ω = submodule_x p ι d ω'
    rw [← sum, eval_poly_add_gl2_transform_polynomials]
    exact congrArg₂ (· + ·) (congrFun (congrArg Prod.fst e) ⟨_, of_target⟩)
      (eval_eq_on_support fun l hl => (set_eval_eq_iff ι).1 (congrArg Prod.snd e) l (tail_span l hl))
  · exact congrFun e ⟨d.1, d.2.1.trans Finset.subset_union_left, d.2.2⟩
  · refine (set_eval_eq_iff ι).2 fun l hl => ?_
    rw [← eval_single_basis]
    exact congrFun e ⟨Finsupp.single l 1,
      Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩

theorem group_action_hyp_product (g : equiv_relabeling_as_monodromy_matrix) (s : Finset ℕ) (φ : monic_homogeneous_degree_condition p) :
    g • build_module_element W ι s φ = kernel_quotient_path_construction W (loc_rename g (eval_finsupp_at_omega ι (hyp s φ))) ⊞₂ g • indexed_module_construction W (identity_basis p ι s) := by
  rw [build_module_element, smul_add_2, group_action_on g ⟨_, hyp_eval_depends_on_vars s φ⟩]
theorem support_subset_divisibility {d : finsupp_zmod_p p} {s : Finset ℕ} (h : d.support ⊆ s) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (identity_basis p ι s) (kernel_quotient_path_construction W (submodule_x p ι d)) :=
  (satisfies_probabilistic_independence_bounds_2 (eval_is_loc d)).atom_in_empty_support (eval_depends_on_support_dense_module_evaluation h)
theorem hyp_divisibility (s : Finset ℕ) (φ : monic_homogeneous_degree_condition p) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (identity_basis p ι s) (kernel_quotient_path_construction W (eval_finsupp_at_omega ι (hyp s φ))) :=
  (satisfies_probabilistic_independence_bounds_2 ⟨_, hyp_eval_depends_on_vars s φ⟩).atom_in_empty_support (hyp_eval_depends_on_vars s φ)
theorem finite_set_is_measurable (I : Finset pair_index_type_entropy_decomposition_determinant) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I (indexed_module_construction W I) := lifted_step_condition (path_x.renaming_preserves_support_admissible_path_inner_product le_top)
theorem constructed_element_is_normal (I : Finset pair_index_type_entropy_decomposition_determinant) : is_nonpositive_on_special_set (indexed_module_construction W I) := implies_probabilistic_independence_bounds_2 ⟨I, path_x.renaming_preserves_support_admissible_path_inner_product le_top⟩
theorem divisibility_dense_module_evaluation (s : Finset ℕ) (φ : monic_homogeneous_degree_condition p) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (identity_basis p ι s) (build_module_element W ι s φ) :=
  (indexed_set_nonempty_closed _).1.box _ (hyp_divisibility s φ) _ (finite_set_is_measurable _)

variable [W.IsDense]
theorem is_integral_dense_module_evaluation (s : Finset ℕ) (φ : monic_homogeneous_degree_condition p) : is_nonpositive_on_special_set (build_module_element W ι s φ) := by
  have top : DependsOn (coordinate_projection_probabilistic_independence_bounds (identity_basis p ι s)) (identity_basis p ι s : Set pair_index_type_entropy_decomposition_determinant) := depends_on_iff_ker_containment.2 le_rfl
  simpa [build_module_element] using (orthogonal_complement_add_preserves_norm (measure_outer_measure_finset_relation (identity_basis p ι s)) ⟨loc_implies_of_map ⟨_, top⟩, (satisfies_probabilistic_independence_bounds_2 ⟨_, top⟩).fixes_implies_periodic ⟨_, top⟩⟩
    ⟨constructed_element_is_normal _, _, finite_set_is_measurable _⟩ (loc_implies_of_map ⟨_, hyp_eval_depends_on_vars s φ⟩) (hyp_divisibility s φ).step_bound_transfer 1).2
theorem independent_of_finset {s t : Finset ℕ} {φ : monic_homogeneous_degree_condition p} (hs : bounded_support_step s φ) (ht : bounded_support_step t φ) :
    build_module_element W ι s φ = build_module_element W ι t φ := by
  have bound_sq : ∀ {s : Finset ℕ} (t : Finset ℕ), bounded_support_step s φ → build_module_element W ι (s ∪ t) φ = build_module_element W ι s φ := fun {s} t hs => by
    rw [← Finset.union_sdiff_self_eq_union, build_module_element, hyp_union_decomposition_dense_module_evaluation_2 fun l hl => hs l (Finset.mem_sdiff.1 hl).2,
      image_union_2, dependent_sum_decomposition_dense_module_evaluation (hyp_eval_depends_on_vars s φ) (image_disjoint ι Finset.disjoint_sdiff), build_module_element]
  rw [← bound_sq t hs, ← bound_sq s ht, Finset.union_comm]
end dense_module_embedding

end entropy_decomposition_determinant.probabilistic_independence_bounds
