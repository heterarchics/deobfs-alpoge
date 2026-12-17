module

public import Proofs.dense_module_construction
import Proofs.step_function_lattice_metric
import Proofs.agreement_on_index_sets

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type}

theorem Loc.exists_index_set {Z : product_finite_type → Γ} (h : Loc Z) : ∃ I, tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker Z) I :=
  h.imp fun _ => depends_on_iff_ker_partition.mp

theorem ker_le_of_equiv {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : measurable_wrt Z' Z) :
    Setoid.ker Z ≤ Setoid.ker Z' := fun ω ω' => h ω ω'

theorem ker_pair_eq_inf (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) :
    Setoid.ker (shifted_pair Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => by simp [Setoid.inf_iff_and, Prod.ext_iff]

theorem weight_eq_H_of_kernel_support {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker Z) I) :
    main_entropy_bound_existence I (Setoid.ker Z) = H Z := (entropy_equals_kernel_entropy (depends_on_iff_ker_partition.mpr h)).symm

theorem smul_F_eq_F_move (g : equiv_relabeling_as_monodromy_matrix) {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : g • W.F x = W.F (x.move g.1) :=
  admissible_structure_entropy_decomposition_determinant.action_commutes_with_embedding_admissible_group_action _ g h

theorem kernel_quotient_valid {Z : product_finite_type → Γ} (h : Loc Z) : (path_x.F (Setoid.ker Z)).is_admissible_path_admissible_path_inner_product :=
  (Loc.exists_index_set h).imp fun _ => path_x.map_F_preserves_support

theorem W_equivariance (g : equiv_relabeling_as_monodromy_matrix) {Z : product_finite_type → Γ} (h : Loc Z) : g • kernel_quotient_path_construction W Z = kernel_quotient_path_construction W (loc_action g Z) := by
  rw [kernel_quotient_path_construction, kernel_quotient_path_construction, smul_F_eq_F_move g (kernel_quotient_valid h), path_x.move_F_action, ker_action_eq_move]

theorem W_eq_of_mutual_equiv {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : measurable_wrt Z Z') (h' : measurable_wrt Z' Z) :
    kernel_quotient_path_construction W Z = kernel_quotient_path_construction W Z' := by rw [kernel_quotient_path_construction, kernel_quotient_path_construction, le_antisymm (ker_le_of_equiv h') (ker_le_of_equiv h)]

theorem W_Z_satisfies_predicate {Z : product_finite_type → Γ} (h : Loc Z) : stabilizer_of_coloring Z (kernel_quotient_path_construction W Z) := fun g hg => by rw [W_equivariance g h, hg]

theorem W_is_equiv [Fintype Γ] : Eqv (kernel_quotient_path_construction W : (product_finite_type → Γ) → W.M.F) := fun g _ hE => W_equivariance g hE.1

theorem W_const_eq_zero (c : Γ) : kernel_quotient_path_construction W (fun _ => c) = 0 := by
  rw [kernel_quotient_path_construction, show Setoid.ker (fun _ : product_finite_type => c) = ⊤ from eq_top_iff.2 fun _ _ _ => rfl]; exact W.B_F_zero_is_zero

theorem inner_W_eq_H {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : measurable_wrt Z' Z) :
    inner_product_form (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W Z') = H Z' := by
  obtain ⟨I, hI⟩ := Loc.exists_index_set h
  obtain ⟨hc, hi⟩ := path_x.F_monotonicity hI (ker_le_of_equiv h')
  rw [kernel_quotient_path_construction, kernel_quotient_path_construction, W.inner_product_on_same_support hc, hi, weight_eq_H_of_kernel_support (le_trans hI (ker_le_of_equiv h'))]

theorem norm_sq_W_eq_H {Z : product_finite_type → Γ} (h : Loc Z) : norm_from_origin (kernel_quotient_path_construction W Z) ^ 2 = H Z :=
  (normed_smul_metric_space.norm_sq_eq_sq_norm _).symm.trans (inner_W_eq_H h fun _ _ e => e)

private theorem common_kernel_support_exists {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I, tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker Z) I ∧ tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker Z') I ∧
      tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker (shifted_pair Z Z')) I :=
  (Loc.exists_index_set (h.shifted_pair h')).imp fun _ hI =>
    ⟨le_trans hI (ker_le_of_equiv (independent_family_measure.indep_left Z Z')),
      le_trans hI (ker_le_of_equiv (independent_family_measure.indep_right Z Z')), hI⟩

theorem W_Z_is_gaussian {Z : product_finite_type → Γ} (h : Loc Z) :
    (kernel_quotient_path_construction W Z).pushforward_measure = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine step_function_structure_entropy_decomposition_determinant.marginal_measure_uniqueness _ fun a => ?_
  show _ = finite_strict_complete_distance.is_pow_of_succ _
  rw [← norm_sq_W_eq_H (W := W) h, kernel_quotient_path_construction, (W.F_d_vanishes (kernel_quotient_valid h)).2, W.step_norm_identity (kernel_quotient_valid h), gaussian_tail_probability_entropy_decomposition_determinant,
    show {z : ℝ | a ≤ (path_x.F (Setoid.ker Z)).norm * z} =
      ((path_x.F (Setoid.ker Z)).norm * ·) ⁻¹' Set.Ici a from rfl,
    ← map_measureReal_apply (measurable_const_mul _) measurableSet_Ici,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 2; ext; simp [sq_nonneg]

theorem dist_sq_W_eq_H_diff {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : measurable_wrt Z' Z) :
    dist (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W Z') ^ 2 = H Z - H Z' := by
  have hip := inner_W_eq_H (W := W) h h'
  unfold normed_smul_metric_space.inner_product_form at hip; rw [norm_sq_W_eq_H h, norm_sq_W_eq_H (h.pair_relation_base h')] at hip; linarith

theorem dist_W_triangle_bound {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W Z') ≤ √(H (shifted_pair Z Z') - H Z') + √(H (shifted_pair Z Z') - H Z) := by
  obtain ⟨I, h₁, h₂, h₃⟩ := common_kernel_support_exists h h'
  have e := W.dist_bound_energy_triangle h₁ h₂
  rwa [← ker_pair_eq_inf, weight_eq_H_of_kernel_support h₁, weight_eq_H_of_kernel_support h₂, weight_eq_H_of_kernel_support h₃] at e

theorem indep_pair_map_add_and_orthogonal {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') :
    kernel_quotient_path_construction W (shifted_pair Z Z') = kernel_quotient_path_construction W Z ⊞₂ kernel_quotient_path_construction W Z' ∧ inner_product_form (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W Z') = 0 := by
  have hp := h.1.shifted_pair h.2.1
  obtain ⟨I, h₁, h₂, h₃⟩ := common_kernel_support_exists h.1 h.2.1
  have hs := W.dist_sq_explicit_formula h₁ h₂
  rw [← ker_pair_eq_inf, weight_eq_H_of_kernel_support h₁, weight_eq_H_of_kernel_support h₂, weight_eq_H_of_kernel_support h₃, h.H] at hs
  have h_trace_zero : normed_smul_metric_space.inner_product_form (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W Z') = 0 := by
    unfold normed_smul_metric_space.inner_product_form; rw [norm_sq_W_eq_H h.1, norm_sq_W_eq_H h.2.1, kernel_quotient_path_construction, kernel_quotient_path_construction, hs (Or.inr (Or.inr rfl))]; ring
  have hb := normed_smul_metric_space.norm_sq_expansion (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W Z')
  rw [h_trace_zero, norm_sq_W_eq_H h.1, norm_sq_W_eq_H h.2.1] at hb
  refine ⟨normed_smul_metric_space.op_characterization ((sq_le_sq₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)).1
    (by rw [norm_sq_W_eq_H hp, h.H, hb]; linarith)) ?_, h_trace_zero⟩
  rw [hb, inner_W_eq_H hp (independent_family_measure.indep_left Z Z'),
    inner_W_eq_H hp (independent_family_measure.indep_right Z Z')]
  linarith

theorem group_action_preserves_components (g : equiv_relabeling_as_monodromy_matrix) (y : W.M.F) : (g • y).pushforward_measure = y.pushforward_measure ∧ (g • y).step_mean = y.step_mean :=
  ⟨finite_strict_complete_distance.map_preserves_matroid_filtration_valuation_4 _ (W.log_bound_invariant g Unit) y, W.invariant_under_group_action_admissible_group_action_2 g y⟩

theorem relation_invariant_under_group_action_probabilistic_independence_bounds (g : equiv_relabeling_as_monodromy_matrix) {n n' y : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (g • n) (g • n') (g • y) := fun a => by
  have e : g • step_function_structure_entropy_decomposition_determinant.of_submodule (y.step a) = step_function_structure_entropy_decomposition_determinant.of_submodule ((g • y).step a) :=
    (step_function_structure_entropy_decomposition_determinant.f_preserves_step _ _ _ _ : finite_strict_complete_distance.lift_filter_from_submodule (W.act.hom g) (W.log_bound_invariant g Unit) (step_function_structure_entropy_decomposition_determinant.of_submodule (y.step a)) = _)
  have inner_product_form : ∀ x z : W.M.F, normed_smul_metric_space.inner_product_form (g • x) (g • z) = normed_smul_metric_space.inner_product_form x z := W.invariant_under_group_action_admissible_group_action_3 g
  simpa only [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, ← e, inner_product_form] using h a

theorem invariant_under_group_action (g : equiv_relabeling_as_monodromy_matrix) {n n' : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (g • n) (g • n') :=
  finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation _ (W.log_bound_invariant g Unit) h

end entropy_decomposition_determinant.probabilistic_independence_bounds
