module

public import Proofs.vojta_zmod_two_decomposition

public import Proofs.shifted_distance_inner_product

import Proofs.gaussian_moment_valuation

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ Θ : Type}

theorem is_nonpositive_on_special_set.step_mean {x : W.M.F} (h : is_nonpositive_on_special_set x) : x.step_mean = 0 := bounded_element_vanishes h

theorem implies_probabilistic_independence_bounds_5 {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : is_nonpositive_on_special_set (W.F x) := F_preserves_property_probabilistic_independence_bounds h

theorem loc_implies_of_construction {Z : product_finite_type → Γ} (h : Loc Z) : is_nonpositive_on_special_set (kernel_quotient_path_construction W Z) := F_preserves_property_probabilistic_independence_bounds (kernel_quotient_valid h)

theorem partition_block.apply_satisfies (B : partition_block) : is_nonpositive_on_special_set (B.top W) ∧ is_nonpositive_on_special_set (B.tag_negate W) := by
  have hloc := independent_family_measure.reindex_is_local B.I
  have det_function_exists : (path_x.transcendence_degree ⊤ B.I).is_admissible_path_admissible_path_inner_product := ⟨B.I, path_x.map_preserves_support_admissible_path_inner_product le_top⟩
  refine ⟨?_, show is_nonpositive_on_special_set (B.g • indexed_module_construction _ B.I) from ?_⟩
  · rw [partition_block.top_eq_g_smul, W_equivariance _ hloc]; exact loc_implies_of_construction (Loc.loc_action hloc _)
  · rw [indexed_module_construction, smul_F_eq_F_move _ det_function_exists]
    exact implies_probabilistic_independence_bounds_5 (is_entropy_decomposition_determinant_3.move det_function_exists B.g.property)


set_option linter.unusedVariables false in
theorem norm_add_nonneg_smul {x x' : W.M.F} (h : is_nonpositive_on_special_set x) (h' : is_nonpositive_on_special_set x') (h'' : is_nonpositive_on_special_set (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, global_stabilizer p → inner_product_form x p = 0 ∧ inner_product_form x' p = 0) (a b : ℝ≥0) :
    is_nonpositive_on_special_set (a • x ⊞₂ b • x') := fun p hp => by
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
  refine (busemann_zero_of_nonneg_combo ?_ ?_ ?_ a b).le <;> rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
  exacts [(h0 p hp).1, (h0 p hp).2, h'' p hp]

private theorem inner_add_smul_linear {n n' x z : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x)
    (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' z)
    (t : ℝ≥0) : inner_product_form z (x ⊞₂ t • n) = inner_product_form z x + t * inner_product_form z n := by
  have ht : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (t • n) (t • n') := by
    show t • n ⊞₂ t • n' = 0
    rw [← normed_smul_metric_space.smul_dist_add, show n ⊞₂ n' = 0 from h, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]
  have k : ∀ y, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (t • n) (t • n') y := fun y hy => by
    rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization ht, normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.inner_smul_right_normed_cone_structure, ← mul_add,
      (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization h y).1 hy, mul_zero]
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.additive_pairing ht (k x hx) (k z hz), normed_smul_metric_space.inner_smul_right_normed_cone_structure]

theorem corner_distance_structure.apply_satisfies {Ξ h_dense_subspace x y : W.M.F} (h_stabilizer_36 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace y) (h : corner_distance_structure Ξ x y)
    (hN : is_nonpositive_on_special_set y) (hk : ∀ p : W.M.F, global_stabilizer p → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace p ∧ inner_product_form Ξ p = 0) (t : ℝ≥0) :
    is_nonpositive_on_special_set (x ⊞₂ t • Ξ) := fun p hp => by
  have hlim := busemann_as_limit_of_shifted_dist Ξ (normed_smul_metric_space.box x (t • Ξ)) (normed_smul_metric_space.box y (t • Ξ))
  simp only [add_smul_iterate] at hlim
  have hle := busemann_inequality_on_ray h_stabilizer_36 (x := normed_smul_metric_space.box x (t • Ξ))
    ((step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.between_add_closed h_stabilizer_36) hy ((step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_smul_x h_stabilizer_36) (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_point_n h_stabilizer_36) t)) (hk p hp).1
  rw [tendsto_nhds_unique hlim (h ▸ (busemann_as_limit_of_shifted_dist Ξ x y).comp
      (Filter.tendsto_atTop_mono (fun _ => le_add_self) Filter.tendsto_id)), zero_mul, add_zero,
    normed_smul_metric_space.inner_symm_normed_cone_structure (normed_smul_metric_space.box y _), inner_add_smul_linear h_stabilizer_36 hy (hk p hp).1 t, normed_smul_metric_space.inner_symm_normed_cone_structure p Ξ,
    (hk p hp).2, mul_zero, add_zero] at hle
  linarith [hN p hp, normed_smul_metric_space.inner_symm_normed_cone_structure p y]


variable [W.IsDense]

theorem of_submodule {I : Finset pair_index_type_entropy_decomposition_determinant} {U : W.M.Sub Unit} (hU : U ∈ step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F I) {ι : Type}
    [Fintype ι] {S : W.M.Sub ι} (hS : is_disjoint_from W I S) :
    finite_strict_complete_distance.is_pow_of_succ (M := W.M) (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι U) = finite_strict_complete_distance.is_pow_of_succ S * finite_strict_complete_distance.is_pow_of_succ U :=
  meet_pow_valuation_multiplicative hU hS

theorem inner_orthogonal_complement_zero {B : partition_block} {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : B.is_pull_family x) (hy : B.twisted_all_steps_in_complement W y) : inner_product_form x y = 0 :=
  smul_preserves_distance B.g⁻¹ x y ▸ bilinear_form_vanishes_property_span (is_nonpositive_on_special_set.g hN _) hx hy

theorem inner_disjoint_support_zero {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {x y : W.M.F} (hN : is_nonpositive_on_special_set x)
    (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' y) : inner_product_form x y = 0 :=
  bilinear_form_vanishes_property_span hN hx (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.sqrt_2 hy hd)

private theorem mem_span_of_indep_family {Γ : Type} {Z : product_finite_type → Γ} {x : W.M.F} (hx : stabilizer_of_coloring Z x) {B : partition_block}
    (hB : B.kernel_refines_block_move Z) : B.is_pull_family x := by
  have h_homogeneous := independent_family_measure.preserved_under_move_independent_family_measure_2 hB B.g⁻¹
  rw [independent_family_measure.move_inverse_eq_default] at h_homogeneous
  have not_indep_x : DependsOn (loc_action B.g⁻¹ Z) ↑B.I := depends_on_iff_ker_partition.2 (by
    simpa [partition_block.kernel_refines_block_move, partition_block.block_to_move, partition_block.identity_basis, tree_node_tree_pullback_submodule.move_identity, tree_node_tree_pullback_submodule.is_pull_family] using h_homogeneous)
  have hc := common_fixed_set_nonempty_closed (X := W.M.F) {g | loc_action g (loc_action B.g⁻¹ Z) = loc_action B.g⁻¹ Z}
  have h : preserves_truncation (loc_action B.g⁻¹ Z) (B.g⁻¹ • x) = B.g⁻¹ • x := katet_metric_space.proj_of_mem_eq_self
    (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty hc.1 hc.2) (fun g hg => stabilizer_of_coloring.smul hx B.g⁻¹ g hg)
  exact (h ▸ averaging_satisfies_support not_indep_x (B.g⁻¹ • x) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 B.I (B.g⁻¹ • x))

theorem inner_indep_families_zero {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring Z x)
    (hy : stabilizer_of_coloring Z' y) : inner_product_form x y = 0 :=
  let ⟨_, h_main_implication_2, eval_linear_fiber_at_infinity⟩ := Indep.indep_implies_exists_basis h
  inner_orthogonal_complement_zero hN (mem_span_of_indep_family hx h_main_implication_2) (stabilizer_of_coloring.sqrt_2 hy eval_linear_fiber_at_infinity)

private theorem atom_in_span {p : W.M.F} (hp : global_stabilizer p) (I : Finset pair_index_type_entropy_decomposition_determinant) : all_steps_in_complement_family W I p :=
  renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.sqrt_2 (I := ∅) (fun g _ _ _ => hp g) (Finset.disjoint_empty_right I)

theorem is_nonpositive_on_special_set.inner_normed_atom_zero {x p : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : exists_renaming_stabilizer_probabilistic_independence_bounds_3 x) (hp : global_stabilizer p) : inner_product_form x p = 0 :=
  bilinear_form_vanishes_property_span hN hx.choose_spec (atom_in_span hp _)

private theorem pythagorean_decomposition_probabilistic_independence_bounds_3 {B : partition_block} {x x' y y' : W.M.F} (hx : is_nonpositive_on_special_set x) (hxB : B.is_pull_family x)
    (hx' : x' = x ∨ x' = 0) (hy : partition_block.twisted_all_steps_in_complement W B y) (hy' : partition_block.twisted_all_steps_in_complement W B y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      inner_product_form (x ⊞₂ y) (x' ⊞₂ y') = inner_product_form x x' + inner_product_form y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hcone : convex_cone_with_addition {z : W.M.F | ∃ a : NNReal, z = a • x} :=
    { zero := ⟨0, (normed_smul_metric_space.zero_smul' x).symm⟩
      smul := fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [ha, mul_smul]⟩
      box := fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨a + b, by
        simpa only [ha, hb, midpoint_zero_left] using add_smul_iterate 0 x a b⟩ }
  refine orthogonal_decomposition_pythagorean hcone (partition_block.set_properties B).1 ?_ ⟨1, (one_smul _ x).symm⟩
    (by rcases hx' with rfl | rfl; exacts [⟨1, (one_smul _ _).symm⟩, hcone.zero]) hy hy'
  rintro _ ⟨a, rfl⟩ z hz
  rw [inner_smul_left_nnreal, inner_orthogonal_complement_zero hx hxB hz, mul_zero]

theorem dist_add_complement_eq {B : partition_block} {x y y' : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : B.is_pull_family x) (hy : B.twisted_all_steps_in_complement W y)
    (hy' : B.twisted_all_steps_in_complement W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  refine ⟨(pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_, ?_⟩
  · simpa using (pythagorean_decomposition_probabilistic_independence_bounds_3 hN hx (Or.inl rfl) hy hy').1
  · simpa only [midpoint_zero_left, op_zero_right] using (pythagorean_decomposition_probabilistic_independence_bounds_3 hN hx (Or.inr rfl) hy hy').2.2.symm

theorem dist_add_indep_eq {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : is_nonpositive_on_special_set x)
    (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z' y) (hy' : stabilizer_of_coloring Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, h_main_implication_2, eval_linear_fiber_at_infinity⟩ := Indep.indep_implies_exists_basis h
  dist_add_complement_eq hN (mem_span_of_indep_family hx h_main_implication_2) (stabilizer_of_coloring.sqrt_2 hy eval_linear_fiber_at_infinity) (stabilizer_of_coloring.sqrt_2 hy' eval_linear_fiber_at_infinity)

theorem norm_add_span_complement {B : partition_block} {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : B.is_pull_family x) (hy : B.twisted_all_steps_in_complement W y) (hN' : is_nonpositive_on_special_set y) :
    is_nonpositive_on_special_set (x ⊞₂ y) := fun p hp => by
  have e := (pythagorean_decomposition_probabilistic_independence_bounds_3 hN hx (Or.inr rfl) hy (y' := p) <| by
    show all_steps_in_complement_family W B.I (B.g⁻¹ • p); rw [hp]; exact atom_in_span hp _).2.1
  rw [midpoint_zero_left, inner_zero_right_normed_cone_structure_3, zero_add] at e
  exact e ▸ hN' p hp

theorem pythagorean_set_decomposition {B : partition_block} {𝒦 : Set W.M.F} (cone_indep_bounds : convex_cone_with_addition 𝒦) (hN : ∀ x ∈ 𝒦, is_nonpositive_on_special_set x ∧ B.is_pull_family x)
    {x x' y y' : W.M.F} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.twisted_all_steps_in_complement W y) (hy' : B.twisted_all_steps_in_complement W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    inner_product_form (x ⊞₂ y) (x' ⊞₂ y') = inner_product_form x x' + inner_product_form y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  orthogonal_decomposition_pythagorean cone_indep_bounds (partition_block.set_properties B).1 (fun u hu _ boolean_component_weight => inner_orthogonal_complement_zero (hN u hu).1 (hN u hu).2 boolean_component_weight)
    hx hx' hy hy'

theorem pythagorean_indep_families {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : is_nonpositive_on_special_set x)
    (hN' : is_nonpositive_on_special_set x') (big_ineq_result : is_nonpositive_on_special_set (x ⊞₂ x')) (hx : stabilizer_of_coloring Z x) (hx' : stabilizer_of_coloring Z x') (hy : stabilizer_of_coloring Z' y)
    (hy' : stabilizer_of_coloring Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    inner_product_form (x ⊞₂ y) (x' ⊞₂ y') = inner_product_form x x' + inner_product_form y y' ∧
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have homogeneous_lift_valuation_coefficient_matrix_encoding := convex_hull_of_two_points x x'
  have height_product_bound_height_invariance_and_dependence : stabilizer_of_coloring Z (x ⊞₂ x') := (fixed_set_of_cocycle_nonempty_closed Z).1.box _ hx _ hx'
  refine orthogonal_decomposition_pythagorean ⟨homogeneous_lift_valuation_coefficient_matrix_encoding.zero, homogeneous_lift_valuation_coefficient_matrix_encoding.smul, homogeneous_lift_valuation_coefficient_matrix_encoding.box⟩ (fixed_set_of_cocycle_nonempty_closed Z').1 ?_
    ⟨1, 0, by rw [one_smul, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right]⟩
    ⟨0, 1, by rw [one_smul, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.midpoint_zero_left]⟩ hy hy'
  rintro _ ⟨a, b, rfl⟩ u hu
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
  refine busemann_zero_of_nonneg_combo ?_ ?_ ?_ a b <;> rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
  exacts [inner_indep_families_zero h hN hx hu, inner_indep_families_zero h hN' hx' hu, (inner_indep_families_zero h big_ineq_result height_product_bound_height_invariance_and_dependence hu).le]

theorem indep_box_projection_eq {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : is_nonpositive_on_special_set x)
    (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z' y) : proj_onto_set (x ⊞₂ y) = proj_onto_set y ∧ (is_nonpositive_on_special_set y → is_nonpositive_on_special_set (x ⊞₂ y)) := by
  have hip : ∀ p, global_stabilizer p → inner_product_form (x ⊞₂ y) p = inner_product_form y p := fun p hp => by
    have e := (pythagorean_indep_families h hN (fun q _ => (normed_smul_metric_space.zero_cone_shift_subtraction_properties q).le)
      (by rwa [normed_smul_metric_space.op_zero_right]) hx (fixed_set_of_cocycle_nonempty_closed Z).1.zero hy (global_stabilizer.span_implies hp Z')).2.1
    rwa [normed_smul_metric_space.midpoint_zero_left, normed_smul_metric_space.inner_zero_right_normed_cone_structure_3, zero_add] at e
  have hinv := common_fixed_set_nonempty_closed (X := W.M.F) Set.univ
  exact ⟨projection_depends_only_on_inner_products (𝒦 := {p | global_stabilizer p}) (by simpa [global_stabilizer] using hinv.1)
    (by simpa [global_stabilizer] using hinv.2) hip, fun h_13 p hp => (hip p hp).trans_le (h_13 p hp)⟩

section
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} {Γ : σ → Type}
  {Z : ∀ α, product_finite_type → Γ α}
private noncomputable def fold_box_list (l : List σ) (u : σ → X) : X := (l.map u).foldr box 0

private theorem fold_box_mem_closed_set {K : Set X} (hK : convex_cone_with_addition K) {u : σ → X} :
    ∀ {l : List σ}, (∀ i ∈ l, u i ∈ K) → fold_box_list l u ∈ K
  | [], _ => hK.zero
  | a :: l, h => hK.box _ (h a (by simp)) _ (fold_box_mem_closed_set hK fun i hi => h i (by simp [hi]))

private theorem fold_box_measurable {u : σ → W.M.F} (hu : ∀ α, stabilizer_of_coloring (Z α) (u α)) (l : List σ) :
    stabilizer_of_coloring (fun ω (β : {β // β ∈ l}) => Z β ω) (fold_box_list l u) :=
  fold_box_mem_closed_set (common_fixed_set_nonempty_closed _).1 fun β hβ =>
    stabilizer_of_coloring.mono (hu β) fun _ _ e => congrFun e ⟨β, hβ⟩

private theorem indep_single_vs_fold_box [Fintype σ] (h : mutually_independent Z) {a : σ} {l : List σ} (ha : a ∉ l) :
    Indep (Z a) (fun ω (β : {β // β ∈ l}) => Z β ω) := by
  classical
  obtain ⟨g, I, disjoint_spans_preserved, dep⟩ := mutually_independent.cardinality_injection_bound h
  have key : Indep (loc_action g (Z a)) (loc_action g fun ω (β : {β // β ∈ l}) => Z β ω) :=
    indep_of_disjoint_index_sets (dep a) (I' := l.toFinset.biUnion I) (fun x y hxy => funext fun β =>
      dep β fun i hi => hxy i (Finset.mem_biUnion.2 ⟨β, List.mem_toFinset.2 β.2, hi⟩))
      ((Finset.disjoint_biUnion_right _ _ _).2 fun β hβ =>
        disjoint_spans_preserved fun e => ha (e ▸ List.mem_toFinset.1 hβ))
  simpa [loc_action, Function.comp_def, Equiv.Perm.inv_def] using Indep.loc_action key g⁻¹

private theorem fold_box_distance_and_properties [W.IsDense] [Fintype σ] (h : mutually_independent Z) {𝒦 : σ → Set W.M.F}
    (cone : ∀ α, convex_cone_with_addition (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring (Z α) x) {x x' : σ → W.M.F}
    (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    ∀ {l : List σ}, l.Nodup →
      is_nonpositive_on_special_set (fold_box_list l x) ∧ is_nonpositive_on_special_set (fold_box_list l x') ∧
      dist (fold_box_list l x) (fold_box_list l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      inner_product_form (fold_box_list l x) (fold_box_list l x') = (l.map fun α => inner_product_form (x α) (x' α)).sum ∧
      box (fold_box_list l x) (fold_box_list l x') = fold_box_list l (fun α => box (x α) (x' α))
  | [], _ => by simp [fold_box_list, op_zero_right, is_nonpositive_on_special_set, zero_cone_shift_subtraction_properties]
  | a :: l, hl => by
    obtain ⟨n, n', d, i, b⟩ := fold_box_distance_and_properties h cone hN hx hx' (List.nodup_cons.1 hl).2
    have ind := indep_single_vs_fold_box h (List.nodup_cons.1 hl).1
    have f := fold_box_measurable (fun α => (hN α _ (hx α)).2) l
    have f' := fold_box_measurable (fun α => (hN α _ (hx' α)).2) l
    obtain ⟨⟨le_add_dup, ha⟩, ⟨na', ha'⟩⟩ := And.intro (hN a _ (hx a)) (hN a _ (hx' a))
    obtain ⟨d₂, i₂, b₂⟩ := pythagorean_indep_families ind le_add_dup na'
      (hN a _ ((cone a).box _ (hx a) _ (hx' a))).1 ha ha' f f'
    refine ⟨(indep_box_projection_eq ind le_add_dup ha f).2 n, (indep_box_projection_eq ind na' ha' f').2 n',
      ?_, ?_, ?_⟩ <;> simp only [fold_box_list, List.map_cons, List.foldr_cons, List.sum_cons] at * <;>
      simp only [d₂, d, i₂, i, b₂, b]

end

theorem full_fold_box_metric_identities {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, product_finite_type → Γ α} {Z' : product_finite_type → Δ}
    (h : mutually_independent Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (cone_indep_bounds : ∀ α, convex_cone_with_addition (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α)
    (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : stabilizer_of_coloring Z' y) (hy' : stabilizer_of_coloring Z' y') :
    is_nonpositive_on_special_set (span_of_finset_pairwise Finset.univ x) ∧
    dist (span_of_finset_pairwise Finset.univ x ⊞₂ y) (span_of_finset_pairwise Finset.univ x' ⊞₂ y') ^ 2 =
      ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    inner_product_form (span_of_finset_pairwise Finset.univ x ⊞₂ y) (span_of_finset_pairwise Finset.univ x' ⊞₂ y') = ∑ α, inner_product_form (x α) (x' α) + inner_product_form y y' ∧
    span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ x' = span_of_finset_pairwise Finset.univ fun α => x α ⊞₂ x' α := by
  have hl := Finset.nodup_toList (Finset.univ : Finset σ)
  obtain ⟨n, n', d, i, b⟩ := fold_box_distance_and_properties h cone_indep_bounds hN hx hx' hl
  have fix : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → stabilizer_of_coloring (fun ω α => Z α ω) (span_of_finset_pairwise .univ u) :=
    fun u hu => stabilizer_of_coloring.mono (fold_box_measurable (fun α => (hN α _ (hu α)).2) _)
      fun _ _ e => funext fun β => congrFun e β
  have hb α : box (x α) (x' α) ∈ 𝒦 α := (cone_indep_bounds α).box _ (hx α) _ (hx' α)
  obtain ⟨d₂, i₂, -⟩ := pythagorean_indep_families h' n n' (b ▸ (fold_box_distance_and_properties h cone_indep_bounds hN hb hb hl).1)
    (fix x hx) (fix x' hx') hy hy'
  exact ⟨n, d₂.trans (by rw [d, Finset.sum_map_toList]),
    i₂.trans (by rw [i, Finset.sum_map_toList]), b⟩

section
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type}
private theorem fold_box_smul_distributes (c : ℝ≥0) (u : σ → X) :
    ∀ l : List σ, c • fold_box_list l u = fold_box_list l (fun i => c • u i)
  | [] => normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3 c
  | _ :: l => (normed_smul_metric_space.smul_dist_add ..).trans (congrArg _ (fold_box_smul_distributes c u l))

private theorem fold_box_single_nonzero [DecidableEq σ] {u : σ → X} {a : σ} (hu : ∀ i, i ≠ a → u i = 0) :
    ∀ {l : List σ}, l.Nodup → fold_box_list l u = if a ∈ l then u a else 0
  | [], _ => rfl
  | b :: l, hl => by
    rw [fold_box_list, List.map_cons, List.foldr_cons, ← fold_box_list,
      fold_box_single_nonzero hu (List.nodup_cons.1 hl).2]
    by_cases hb : a = b <;> simp_all [op_zero_right, op_commutativity (0 : X), eq_comm]

end

theorem exists_normed_set_containing_family {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, product_finite_type → Γ α} (h : mutually_independent Z)
    {x : σ → W.M.F} (hx : ∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_coloring (Z α) (x α)) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, is_nonpositive_on_special_set y := by
  classical
  obtain ⟨l, hl, hσ⟩ : ∃ l : List σ, l.Nodup ∧ ∀ α, α ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩
  have P (c d : σ → ℝ≥0) := fold_box_distance_and_properties h (𝒦 := fun α => {y | ∃ c : ℝ≥0, y = c • x α})
    (fun α => ⟨⟨0, (zero_smul' _).symm⟩, fun c _ ⟨d, e⟩ => ⟨c * d, e ▸ (mul_smul c d _).symm⟩,
      fun _ ⟨a, e⟩ _ ⟨b, e'⟩ => ⟨a + b, e ▸ e' ▸ op_smul_add a b _⟩⟩)
    (fun α _ ⟨c, e⟩ => e ▸ ⟨fun p hp => (normed_smul_metric_space.inner_smul_left_nnreal ..).trans_le
      (mul_nonpos_of_nonneg_of_nonpos c.2 ((hx α).1 p hp)), fun g hg => by
        rw [smul_comm, (hx α).2 g hg]⟩) (x := fun α => c α • x α) (x' := fun α => d α • x α)
    (fun α => ⟨c α, rfl⟩) (fun α => ⟨d α, rfl⟩) hl
  have height_product_bound_height_invariance_and_dependence (c d : σ → ℝ≥0) : box (fold_box_list l fun α => c α • x α) (fold_box_list l fun α => d α • x α) =
      fold_box_list l fun α => (c + d) α • x α := by
    simp only [(P c d).2.2.2.2, op_smul_add, Pi.add_apply]
  refine ⟨{y | ∃ c : σ → ℝ≥0, y = fold_box_list l fun α => c α • x α},
    ⟨⟨0, ((fold_box_smul_distributes 0 x _).symm.trans (zero_smul' _)).symm⟩, ?_, ?_, ?_⟩, fun α => ?_, ?_⟩
  · exact fun a _ ⟨c, e⟩ => ⟨fun α => a * c α, e ▸ (fold_box_smul_distributes a _ _).trans (by simp [mul_smul])⟩
  · exact fun _ ⟨c, e⟩ _ ⟨d, e'⟩ => ⟨c + d, e ▸ e' ▸ height_product_bound_height_invariance_and_dependence c d⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ _ ⟨e, rfl⟩
    rw [height_product_bound_height_invariance_and_dependence, (P e (c + d)).2.2.2.1, (P e c).2.2.2.1, (P e d).2.2.2.1, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun α _ => ?_)
    simp only [Pi.add_apply, normed_smul_metric_space.inner_smul_left_nnreal, normed_smul_metric_space.inner_smul_right_normed_cone_structure, NNReal.coe_add]
    ring
  · refine ⟨fun β => if β = α then 1 else 0, ?_⟩
    rw [fold_box_single_nonzero (a := α) (fun i hi => by simp [hi]) hl]
    simp [hσ]
  · exact fun _ ⟨c, e⟩ => e ▸ (P c c).1


private theorem orthogonal_pair_inner_product_zero {a a' y : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') (hy : inner_product_form a y = 0)
    (hy' : inner_product_form a' y = 0) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a a' y ∧ inner_product_form a y = 0 ∧ inner_product_form a' y = 0 :=
  ⟨(step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization h y).2 (by rw [normed_smul_metric_space.inner_symm_normed_cone_structure y a, normed_smul_metric_space.inner_symm_normed_cone_structure y a', hy, hy', add_zero]),
    hy, hy'⟩

theorem orthogonal_in_cone_inner_product_zero {B : partition_block} {a a' y : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') (ha : is_nonpositive_on_special_set a ∧ B.is_pull_family a)
    (ha' : is_nonpositive_on_special_set a' ∧ B.is_pull_family a') (hy : B.twisted_all_steps_in_complement W y) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a a' y ∧ inner_product_form a y = 0 ∧ inner_product_form a' y = 0 :=
  orthogonal_pair_inner_product_zero h (inner_orthogonal_complement_zero ha.1 ha.2 hy) (inner_orthogonal_complement_zero ha'.1 ha'.2 hy)

theorem orthogonal_positive_inner_product_zero {a a' p : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') (ha : is_nonpositive_on_special_set a ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 a) (ha' : is_nonpositive_on_special_set a' ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 a')
    (hp : global_stabilizer p) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a a' p ∧ inner_product_form a p = 0 ∧ inner_product_form a' p = 0 :=
  orthogonal_pair_inner_product_zero h (is_nonpositive_on_special_set.inner_normed_atom_zero ha.1 ha.2 hp) (is_nonpositive_on_special_set.inner_normed_atom_zero ha'.1 ha'.2 hp)

private theorem normed_add_smul_orthogonal [W.IsDense] {a a' x : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') (ha : is_nonpositive_on_special_set a ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 a)
    (ha' : is_nonpositive_on_special_set a' ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 a') (hx : is_nonpositive_on_special_set x) (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a a' x) (c : ℝ≥0) :
    is_nonpositive_on_special_set (x ⊞₂ c • a) := fun p hp => by
  obtain ⟨derivation_value_valuation_bound, hap, -⟩ := orthogonal_positive_inner_product_zero h ha ha' hp
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure, inner_add_smul_linear h hk derivation_value_valuation_bound c, normed_smul_metric_space.inner_symm_normed_cone_structure p x, normed_smul_metric_space.inner_symm_normed_cone_structure p a, hap, mul_zero,
    add_zero]
  exact hx p hp

theorem normed_add_smul_orthogonal_both {a a' x : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') (ha : is_nonpositive_on_special_set a ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 a)
    (ha' : is_nonpositive_on_special_set a' ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 a')
    (hx : is_nonpositive_on_special_set x) (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a a' x) (c : ℝ≥0) : is_nonpositive_on_special_set (x ⊞₂ c • a) ∧ is_nonpositive_on_special_set (x ⊞₂ c • a') :=
  ⟨normed_add_smul_orthogonal h ha ha' hx hk c, normed_add_smul_orthogonal (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.symm h) ha' ha hx hk.symm c⟩

theorem swap_sum_components {B : partition_block} {x witt_index_inr_inr_inr_inl : W.M.F} (hx : is_nonpositive_on_special_set x ∧ B.is_pull_family x) (hxc : is_nonpositive_on_special_set witt_index_inr_inr_inr_inl ∧ B.is_pull_family witt_index_inr_inr_inr_inl)
    (h : x ⊞₂ witt_index_inr_inr_inr_inl = B.top W) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x (witt_index_inr_inr_inr_inl ⊞₂ B.tag_negate W) ∧ is_nonpositive_on_special_set (witt_index_inr_inr_inr_inl ⊞₂ B.tag_negate W) ∧ B.is_pull_family (witt_index_inr_inr_inr_inl ⊞₂ B.tag_negate W) ∧
    ∀ u, B.is_pull_family u → (step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x (witt_index_inr_inr_inr_inl ⊞₂ B.tag_negate W) u ↔ inner_product_form u (B.top W) ≤ inner_product_form u x + inner_product_form u witt_index_inr_inr_inr_inl) := by
  have h_le_two_s_minus_t := (partition_block.top_relation (W := W) B).symm
  have unit_ball_embedding := (partition_block.predicate_implies_measure_equality hxc.2).symm
  have top_relation : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x (box witt_index_inr_inr_inr_inl (partition_block.tag_negate W B)) := by
    unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair
    rw [← step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.indep_add_assoc h_le_two_s_minus_t (partition_block.predicate_implies_measure_equality hx.2).symm unit_ball_embedding, h]
    exact partition_block.top_relation B
  have h_partition_top := (partition_block.top_tree_pullback_submodule (W := W) B).2
  refine ⟨top_relation, fun p hp => ?_, (bounded_fixed_set_nonempty_closed (X := W.M.F) B).1.box _ hxc.2 _ h_partition_top,
    fun u hu => ?_⟩
  · have hoff : partition_block.twisted_all_steps_in_complement W B p := stabilizer_of_coloring.sqrt_2 (global_stabilizer.span_implies hp fun _ => ())
      ⟨⟨∅, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
    rw [inner_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.additive_pairing h_le_two_s_minus_t unit_ball_embedding (partition_block.separation_under_open_subset hoff).symm, inner_symm_normed_cone_structure p, inner_symm_normed_cone_structure p]
    linarith [inner_orthogonal_complement_zero hxc.1 hxc.2 hoff, inner_orthogonal_complement_zero (partition_block.apply_satisfies B).2 h_partition_top hoff]
  · have e := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization (partition_block.top_relation B) u).1 (partition_block.predicate_implies_measure_equality hu)
    have le := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.determinant_increases_distance top_relation u
    rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization top_relation]
    rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.additive_pairing h_le_two_s_minus_t unit_ball_embedding (partition_block.predicate_implies_measure_equality hu).symm] at le ⊢
    constructor <;> intro h <;> linarith


theorem zero_implies_vanishing_under_hypothesis (h : product_multiplicativity_entropy_decomposition_determinant path_x.is_admissible_path_admissible_path_inner_product W.F) {x : W.M.F} (hx : x.step_mean = 0) : is_nonpositive_on_special_set x := by
  intro p hp
  have dense : ∀ S : W.M.Sub Unit, ∀ ε > 0, ∃ S', W.sub_module_closure_inductive S' ∧ valued_lattice.D1_lt_d S S' < ε := fun S =>
    (by rw [admissible_structure_entropy_decomposition_determinant.IsDense.dense]; trivial : S ∈ W.M.sub_approximation_closure W.step_family Unit)
  have e : p.is_rat_of.translate_step p.step_mean = p := by
    simp only [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.step_add_compose, neg_add_cancel, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
  rw [← e, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, W.invariant_element_is_zero h dense p fun g => hp g, inner_zero_right_normed_cone_structure_3, hx,
    mul_zero, add_zero]


end entropy_decomposition_determinant.probabilistic_independence_bounds
