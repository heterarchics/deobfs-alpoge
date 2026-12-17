module

public import Proofs.dense_module_construction
import Proofs.modular_lattice_step_metric
import Proofs.index_agreement_congruence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type}

theorem Loc.implies_exists {Z : product_finite_type → Γ} (h : Loc Z) : ∃ I, tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker Z) I :=
  h.imp fun _ => depends_on_iff_ker_containment.1
theorem kernel_monotone_under_refinement {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : measurable_wrt Z' Z) : Setoid.ker Z ≤ Setoid.ker Z' :=
  fun _ _ e => h _ _ e
theorem kernel_of_pairwise_map_eq_inf (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : Setoid.ker (computable_pair_computable_function_closure_5_2 Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff
theorem finite_kernel_represents_hull {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker Z) I) : entropy_of_map I (Setoid.ker Z) = H Z :=
  (entropy_eq_quotient_card (depends_on_iff_ker_containment.2 h)).symm
theorem group_action_commutes_with_F (g : equiv_relabeling_as_monodromy_matrix) {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.exact_normal_structure) : g • W.F x = W.F (x.move g.1) := W.action_commutes_with_embedding_admissible_group_action g h

theorem kernel_F_is_valid_point {Z : product_finite_type → Γ} (h : Loc Z) : (path_x.F (Setoid.ker Z)).exact_normal_structure := h.implies_exists.imp fun _ => path_x.F_preserves_support
theorem group_action_on (g : equiv_relabeling_as_monodromy_matrix) {Z : product_finite_type → Γ} (h : Loc Z) : g • kernel_quotient_path_construction W Z = kernel_quotient_path_construction W (loc_rename g Z) := by
  rw [kernel_quotient_path_construction, kernel_quotient_path_construction, group_action_commutes_with_F g (kernel_F_is_valid_point h), path_x.move_f_eq_smul, rename_ker_eq_move]
theorem invariant_under_mutual_refinement {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : measurable_wrt Z Z') (h' : measurable_wrt Z' Z) : kernel_quotient_path_construction W Z = kernel_quotient_path_construction W Z' := by
  rw [kernel_quotient_path_construction, kernel_quotient_path_construction, le_antisymm (kernel_monotone_under_refinement h') (kernel_monotone_under_refinement h)]
theorem satisfies_probabilistic_independence_bounds_2 {Z : product_finite_type → Γ} (h : Loc Z) : stabilizer_of_fixed_point Z (kernel_quotient_path_construction W Z) := fun g hg => by rw [group_action_on g h, hg]
theorem gaussian_measure_finite_type_equivalence [Fintype Γ] : Eqv (kernel_quotient_path_construction W : (product_finite_type → Γ) → W.M.F) := fun g _ hE => group_action_on g hE.1
theorem gaussian_measure_constant_zero (c : Γ) : kernel_quotient_path_construction W (fun _ => c) = 0 := by
  rw [kernel_quotient_path_construction, show Setoid.ker (fun _ : product_finite_type => c) = ⊤ from top_le_iff.1 fun _ _ _ => rfl]
  exact W.B_F_zero
private theorem kernel_norm_sq_eq_entropy {Z : product_finite_type → Γ} (h : Loc Z) : (path_x.F (Setoid.ker Z)).norm ^ 2 = H Z := by
  obtain ⟨I, hI⟩ := h.implies_exists
  rw [(path_x.F_preserves_support hI).norm_sq_eq_inner_admissible_path_inner_product, (path_x.inner_monotone_and_decomposition hI le_rfl).2, finite_kernel_represents_hull hI]
theorem gaussian_measure_is_gaussian_real {Z : product_finite_type → Γ} (h : Loc Z) : (kernel_quotient_path_construction W Z).C_measure_equals = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine step_function_structure_entropy_decomposition_determinant.unique_by_step _ fun a => ?_
  have map := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (path_x.F (Setoid.ker Z)).norm
  rw [mul_zero, mul_one] at map
  rw [kernel_quotient_path_construction, finite_strict_complete_distance.val_unfold, W.step_norm_identity (kernel_F_is_valid_point h), gaussian_tail_probability_entropy_decomposition_determinant, ← kernel_norm_sq_eq_entropy h, Real.toNNReal_of_nonneg (sq_nonneg _),
    ← map, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl
theorem gaussian_variance_eq_entropy {Z : product_finite_type → Γ} (h : Loc Z) : norm_from_origin (kernel_quotient_path_construction W Z) ^ 2 = H Z := by
  rw [kernel_quotient_path_construction, (W.f_d_valuation_zero (kernel_F_is_valid_point h)).2, kernel_norm_sq_eq_entropy h]
theorem cross_inner_product_eq_entropy_sub {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : measurable_wrt Z' Z) :
    inner_product_form (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W Z') = H Z' := by
  obtain ⟨I, hI⟩ := h.implies_exists
  have chain := path_x.inner_monotone_and_decomposition hI (kernel_monotone_under_refinement h')
  rw [kernel_quotient_path_construction, kernel_quotient_path_construction, W.inner_product_on_same_support chain.1, chain.2, finite_kernel_represents_hull (hI.trans (kernel_monotone_under_refinement h'))]
theorem dist_sq_eq_entropy_diff {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : measurable_wrt Z' Z) :
    dist (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W Z') ^ 2 = H Z - H Z' := by
  rw [dist_sq_formula_geodesic_square_embedding, gaussian_variance_eq_entropy h, gaussian_variance_eq_entropy (h.pair_is_dependent h'), cross_inner_product_eq_entropy_sub h h']
  ring
theorem dist_bound_via_join_entropy {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W Z') ≤ √(H (computable_pair_computable_function_closure_5_2 Z Z') - H Z') + √(H (computable_pair_computable_function_closure_5_2 Z Z') - H Z) := by
  obtain ⟨I, hI⟩ := (h.computable_pair_computable_function_closure_5_2 h').implies_exists
  have h₁ : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker Z) I := hI.trans ((kernel_of_pairwise_map_eq_inf Z Z').le.trans inf_le_left)
  have h₂ : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker Z') I := hI.trans ((kernel_of_pairwise_map_eq_inf Z Z').le.trans inf_le_right)
  rw [← finite_kernel_represents_hull hI, ← finite_kernel_represents_hull h₁, ← finite_kernel_represents_hull h₂, kernel_of_pairwise_map_eq_inf]
  exact W.dist_bound_via_meet h₁ h₂
theorem independent_gaussian_additivity {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') :
    kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 Z Z') = kernel_quotient_path_construction W Z ⊞₂ kernel_quotient_path_construction W Z' ∧ inner_product_form (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W Z') = 0 := by
  have loc := h.1.computable_pair_computable_function_closure_5_2 h.2.1
  obtain ⟨I, hI⟩ := loc.implies_exists
  have h₁ : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker Z) I := hI.trans ((kernel_of_pairwise_map_eq_inf Z Z').le.trans inf_le_left)
  have h₂ : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker Z') I := hI.trans ((kernel_of_pairwise_map_eq_inf Z Z').le.trans inf_le_right)
  have greedy_orthogonal_outside : inner_product_form (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W Z') = 0 := by
    have sq : dist (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W Z') ^ 2 = _ := W.dist_squared_formula_special_case h₁ h₂
      (.inr (.inr (by rw [← kernel_of_pairwise_map_eq_inf, finite_kernel_represents_hull hI, finite_kernel_represents_hull h₁, finite_kernel_represents_hull h₂, h.H])))
    rw [← kernel_of_pairwise_map_eq_inf, finite_kernel_represents_hull hI, finite_kernel_represents_hull h₁, finite_kernel_represents_hull h₂, h.H, dist_sq_formula_geodesic_square_embedding, gaussian_variance_eq_entropy h.1, gaussian_variance_eq_entropy h.2.1] at sq
    linarith
  have sum : norm_from_origin (kernel_quotient_path_construction W Z ⊞₂ kernel_quotient_path_construction W Z') ^ 2 = H Z + H Z' := by
    rw [norm_add_sq_x, gaussian_variance_eq_entropy h.1, gaussian_variance_eq_entropy h.2.1, greedy_orthogonal_outside, mul_zero, add_zero]
  refine ⟨midpoint_eq_of_diam_bound ((sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 ?_) ?_, greedy_orthogonal_outside⟩
  · rw [sum, gaussian_variance_eq_entropy loc, h.H]
  · rw [sum, cross_inner_product_eq_entropy_sub loc fun _ _ e => congrArg Prod.fst e, cross_inner_product_eq_entropy_sub loc fun _ _ e => congrArg Prod.snd e]

theorem group_action_preserves_moments (g : equiv_relabeling_as_monodromy_matrix) (y : W.M.F) : (g • y).C_measure_equals = y.C_measure_equals ∧ (g • y).step_mean = y.step_mean :=
  ⟨step_function_structure_entropy_decomposition_determinant.map_measure_preserved _ (W.log_bound_invariant g Unit) (W.act.hom g).hom_map_top_hom_submodule_lattice_action_2 y, W.action_preserves_admissible_group_action g y⟩
theorem group_action_preserves_relation_probabilistic_independence_bounds_3 (g : equiv_relabeling_as_monodromy_matrix) {n n' y : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' y) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (g • n) (g • n') (g • y) := fun a => by
  have ind : step_function_structure_entropy_decomposition_determinant.ite_one_zero ((g • y).step a) = g • step_function_structure_entropy_decomposition_determinant.ite_one_zero (y.step a) :=
    (step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_2 _ (W.log_bound_invariant g Unit) (W.act.hom g).hom_map_top_hom_submodule_lattice_action_2 _).symm
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, ind, smul_invariant_pairing, smul_invariant_pairing]
  exact h a
theorem group_action_preserves_relation_probabilistic_independence_bounds_4 (g : equiv_relabeling_as_monodromy_matrix) {n n' : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (g • n) (g • n') := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, ← smul_add_2, h, smul_zero_eq_zero_indexed_family_kernel_2]

end entropy_decomposition_determinant.probabilistic_independence_bounds
