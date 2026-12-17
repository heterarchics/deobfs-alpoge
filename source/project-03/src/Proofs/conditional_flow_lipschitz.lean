module

public import Proofs.approximate_independence
import Proofs.measurable_independence
import Proofs.coordinate_projection_measurable

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ Δ Θ : Type}

open Classical in
def step_indicator_diff_orthogonal_pair_lattice_steps (θ : ℝ≥0) (u : W.M.F) : W.M.F :=
  if h : exists_coloring_stabilizer_probabilistic_independence_bounds_2 u then proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds h.choose) (u ⊞₂ θ • indexed_module_construction W h.choose) else u
open Classical in
def closed_under [Fintype Γ] [AddCommGroup Γ] (l : ℝ≥0) (y : (product_finite_type → Γ) → W.M.F) (E : product_finite_type → Γ) : W.M.F :=
  if h : ∃ E' : product_finite_type → Γ, uniform_random_variable (computable_pair_computable_function_closure_5_2 E E') then proj_onto_config_range E (y h.choose ⊞₂ l • kernel_quotient_path_construction W fun ω => E ω + h.choose ω) else 0

variable {W} [W.IsDense]
private theorem flow_map_via_finset_shift {I : Finset pair_index_type_entropy_decomposition_determinant} {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_2 u) (hI : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I u) (θ : ℝ≥0) :
    step_indicator_diff_orthogonal_pair_lattice_steps W θ u = proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds I) (u ⊞₂ θ • indexed_module_construction W I) := by
  rw [step_indicator_diff_orthogonal_pair_lattice_steps, dite_eq_left hu]
  exact coordinate_projection_support.projection_independent_of_index_set (hu.choose_spec.atom_in_empty_support (coordinate_projection_support.reindex_depends_on _)) hI θ
omit [W.IsDense] in
private theorem exists_coloring_stabilizer_probabilistic_independence_bounds_2.g {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_2 u) (g : equiv_relabeling_as_monodromy_matrix) : exists_coloring_stabilizer_probabilistic_independence_bounds_2 (g • u) :=
  let ⟨I, hI⟩ := hu
  (hI.smul g).satisfies_loc_implies_periodic ((image_preserves_automorphic_data I).1.loc_rename g)
omit [W.IsDense] in
private theorem kernel_equality_implies_mutual_relation {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Setoid.ker Z = Setoid.ker Z') :
    measurable_wrt Z Z' ∧ measurable_wrt Z' Z := ⟨fun _ _ e => h.ge e, fun _ _ e => h.le e⟩

theorem flow_commutes_with_group_action_probabilistic_independence_bounds_2 (g : equiv_relabeling_as_monodromy_matrix) {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_2 u) (θ : ℝ≥0) : g • step_indicator_diff_orthogonal_pair_lattice_steps W θ u = step_indicator_diff_orthogonal_pair_lattice_steps W θ (g • u) := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := g.2
  obtain ⟨I, hI⟩ := id hu
  have hg := left_kernel_of_one_minus_eps.mono (Finset.subset_union_right (s₁ := I))
  have on := (hI.atom_in_empty_support (coordinate_projection_support.reindex_depends_on I)).mono (Finset.subset_union_left (s₂ := J))
  have T_r_determine_point := kernel_equality_implies_mutual_relation ((rename_ker_eq_move g (coordinate_projection_probabilistic_independence_bounds (I ∪ J))).trans (hg.perm_moves_index_set.1.trans (perm_kernel_eq _).symm))
  rw [flow_map_via_finset_shift hu on, flow_map_via_finset_shift (hu.g g) (on.renaming hg), barycenter_equivariance_probabilistic_independence_bounds_2, smul_add_2, smul_comm, coordinate_projection_support.renaming_fixes_construction hg,
    barycenter_well_defined T_r_determine_point.1 T_r_determine_point.2]
theorem step_indicator_diff_as_Ioc_indicators {B : partition_block} {T : product_finite_type → Γ} (hB : B.Is T) {u : W.M.F} (hu : stabilizer_of_fixed_point T u) (θ : ℝ≥0) :
    step_indicator_diff_orthogonal_pair_lattice_steps W θ u = proj_onto_config_range T (u ⊞₂ θ • B.int_neg_primrec W) := by
  have plus := (hu.satisfies_loc_implies_periodic hB.implies_loc).g B.g⁻¹
  have T_r_determine_point := kernel_equality_implies_mutual_relation ((rename_ker_eq_move B.g (coordinate_projection_probabilistic_independence_bounds B.I)).trans hB.symm)
  rw [← smul_inv_smul B.g (step_indicator_diff_orthogonal_pair_lattice_steps W θ u), flow_commutes_with_group_action_probabilistic_independence_bounds_2 _ (hu.satisfies_loc_implies_periodic hB.implies_loc), flow_map_via_finset_shift plus (hu.on hB.ge), barycenter_equivariance_probabilistic_independence_bounds_2, smul_add_2,
    smul_inv_smul, smul_comm, barycenter_well_defined T_r_determine_point.1 T_r_determine_point.2, partition_block.int_neg_primrec]
theorem flow_is_lipschitz {u u' : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_2 u) (hu' : exists_coloring_stabilizer_probabilistic_independence_bounds_2 u') (θ : ℝ≥0) :
    dist (step_indicator_diff_orthogonal_pair_lattice_steps W θ u) (step_indicator_diff_orthogonal_pair_lattice_steps W θ u') ≤ dist u u' := by
  obtain ⟨I, hI⟩ := id hu
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := id hu'
  rw [flow_map_via_finset_shift hu ((hI.atom_in_empty_support (coordinate_projection_support.reindex_depends_on I)).mono (Finset.subset_union_left (s₂ := J))),
    flow_map_via_finset_shift hu' ((left_kernel_of_one_minus_eps.atom_in_empty_support (coordinate_projection_support.reindex_depends_on J)).mono (Finset.subset_union_right (s₁ := I)))]
  refine ((proj_lipschitz_one_convex_geometry_busemann ((config_range_nonempty_closed _).1.cone_is_star_convex (config_range_nonempty_closed _).2)).dist_le_mul _ _).trans ?_
  simpa using shift_isometry u (θ • indexed_module_construction W (I ∪ J)) u' (θ • indexed_module_construction W (I ∪ J))
theorem flow_preserves_membership {Z : product_finite_type → Γ} (morphism_evaluation_at_points : Loc Z) {u : W.M.F} (hu : stabilizer_of_fixed_point Z u) (θ : ℝ≥0) : stabilizer_of_fixed_point Z (step_indicator_diff_orthogonal_pair_lattice_steps W θ u) :=
  fun g hg => by rw [flow_commutes_with_group_action_probabilistic_independence_bounds_2 g (hu.satisfies_loc_implies_periodic morphism_evaluation_at_points), hu g hg]

private theorem flow_shift_approximation_bound {B : partition_block} {T₁ : product_finite_type → Γ} {Z : product_finite_type → Δ} (hB : B.Is T₁) (morphism_evaluation_at_points : B.is_compatible_with Z) {u₁ sum_problem_instance_parameters : W.M.F}
    (h₁ : stabilizer_of_fixed_point T₁ u₁) (h₂ : stabilizer_of_fixed_point Z sum_problem_instance_parameters) (θ : ℝ≥0) (n₁ : is_nonpositive_on_special_set u₁) (n₁' : is_nonpositive_on_special_set (step_indicator_diff_orthogonal_pair_lattice_steps W θ u₁)) :
    dist (step_indicator_diff_orthogonal_pair_lattice_steps W θ (u₁ ⊞₂ sum_problem_instance_parameters)) (step_indicator_diff_orthogonal_pair_lattice_steps W θ u₁ ⊞₂ step_indicator_diff_orthogonal_pair_lattice_steps W θ sum_problem_instance_parameters) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • B.int_neg_primrec W) (step_indicator_diff_orthogonal_pair_lattice_steps W θ u₁) * norm_from_origin (proj_onto_special_set (step_indicator_diff_orthogonal_pair_lattice_steps W θ sum_problem_instance_parameters)) := by
  obtain ⟨A, hA⟩ := (morphism_evaluation_at_points.1.loc_rename B.g⁻¹).implies_exists
  have block_to_move_alt : sqrt_2 B.I ≤ Setoid.ker (loc_rename B.g⁻¹ Z) := by
    rw [← tree_node_tree_pullback_submodule.move_le_iff_le B.g.1, rename_ker_eq_move, ← tree_node_tree_pullback_submodule.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact morphism_evaluation_at_points.2
  have order_bound : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 B.I (B.g⁻¹ • u₁) := h₁.on hB.ge
  have h_support_bound : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (A \ B.I) (B.g⁻¹ • sum_problem_instance_parameters) :=
    (h₂.smul B.g⁻¹).atom_in_empty_support (depends_on_iff_ker_containment.2 ((complement_of_set_difference A B.I).le.trans (sup_le hA block_to_move_alt)))
  have p₁ := h₁.satisfies_loc_implies_periodic hB.implies_loc
  have p₂ := h₂.satisfies_loc_implies_periodic morphism_evaluation_at_points.1
  have p : exists_coloring_stabilizer_probabilistic_independence_bounds_2 (u₁ ⊞₂ sum_problem_instance_parameters) := stabilizer_of_fixed_point.satisfies_loc_implies_periodic ((config_range_nonempty_closed _).1.box _ (h₁.mono (renaming_stabilizer_and_projections.relation_left_projection T₁ Z)) _
    (h₂.mono (renaming_stabilizer_and_projections.relation_right_projection T₁ Z))) (hB.implies_loc.computable_pair_computable_function_closure_5_2 morphism_evaluation_at_points.1)
  have on : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (B.I ∪ A \ B.I) (B.g⁻¹ • u₁ ⊞₂ B.g⁻¹ • sum_problem_instance_parameters) := (indexed_set_nonempty_closed _).1.box
    _ (order_bound.mono Finset.subset_union_left) _ (h_support_bound.mono Finset.subset_union_right)
  have key := coordinate_projection_support.distance_bound_projection_error Finset.disjoint_sdiff order_bound h_support_bound θ (n₁.g _)
    (by rw [← flow_map_via_finset_shift (p₁.g _) order_bound, ← flow_commutes_with_group_action_probabilistic_independence_bounds_2 _ p₁]; exact n₁'.g _)
  have neg : θ • indexed_module_construction W B.I = B.g⁻¹ • θ • B.int_neg_primrec W := by rw [smul_comm, partition_block.int_neg_primrec, inv_smul_smul]
  rwa [← flow_map_via_finset_shift (smul_add_2 B.g⁻¹ u₁ sum_problem_instance_parameters ▸ p.g B.g⁻¹) on, ← flow_map_via_finset_shift (p₁.g _) order_bound, ← flow_map_via_finset_shift (p₂.g _) h_support_bound, ← smul_add_2,
    ← flow_commutes_with_group_action_probabilistic_independence_bounds_2 _ p, ← flow_commutes_with_group_action_probabilistic_independence_bounds_2 _ p₁, ← flow_commutes_with_group_action_probabilistic_independence_bounds_2 _ p₂, neg, ← smul_add_2, ← smul_add_2, _root_.dist_smul, _root_.dist_smul,
    (canonical_projection_properties _ _).1] at key
theorem flow_shift_bound_independent_case [Fintype Γ] {T₁ : product_finite_type → Γ} {Z : product_finite_type → Δ} (hT : uniform_random_variable T₁) (h : Indep T₁ Z) {u₁ sum_problem_instance_parameters : W.M.F}
    (h₁ : stabilizer_of_fixed_point T₁ u₁) (h₂ : stabilizer_of_fixed_point Z sum_problem_instance_parameters) (θ : ℝ≥0) (n₁ : is_nonpositive_on_special_set u₁) (n₁' : is_nonpositive_on_special_set (step_indicator_diff_orthogonal_pair_lattice_steps W θ u₁)) :
    dist (step_indicator_diff_orthogonal_pair_lattice_steps W θ (u₁ ⊞₂ sum_problem_instance_parameters)) (step_indicator_diff_orthogonal_pair_lattice_steps W θ u₁ ⊞₂ step_indicator_diff_orthogonal_pair_lattice_steps W θ sum_problem_instance_parameters) ^ 2 ≤
      2 * (norm_from_origin u₁ + θ * √(H T₁)) * norm_from_origin (proj_onto_special_set (step_indicator_diff_orthogonal_pair_lattice_steps W θ sum_problem_instance_parameters)) := by
  obtain ⟨B, hB, morphism_evaluation_at_points⟩ := hT.indep_exists_block h
  refine (flow_shift_approximation_bound hB morphism_evaluation_at_points h₁ h₂ θ n₁ n₁').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (norm_nonneg_normed_cone_structure_2 _))
  have neg : norm_from_origin (B.int_neg_primrec W) = √(H T₁) := by
    rw [(dist_zero_characterization B.H_dominates_image).1, hB.top, ← gaussian_variance_eq_entropy (W := W) hT.1, Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)]
  have triangular_map := dist_triangle_left (u₁ ⊞₂ θ • B.int_neg_primrec W) 0 u₁
  rw [dist_self_add_eq_norm, norm_smul_normed_cone_structure, neg, add_comm] at triangular_map
  rw [step_indicator_diff_as_Ioc_indicators hB h₁]
  exact (proj_le_any_point_in_set ((config_range_nonempty_closed T₁).1.cone_is_star_convex (config_range_nonempty_closed T₁).2) _ (config_range_nonempty_closed T₁).1.zero).trans triangular_map
theorem flow_shift_decomposition_probabilistic_independence_bounds [Fintype Γ] {T₁ : product_finite_type → Γ} {Z : product_finite_type → Δ} (hT : uniform_random_variable T₁) (h : Indep T₁ Z) {sum_problem_instance_parameters : W.M.F} (h₂ : stabilizer_of_fixed_point Z sum_problem_instance_parameters)
    {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) : step_indicator_diff_orthogonal_pair_lattice_steps W θ (ϱ • kernel_quotient_path_construction W T₁ ⊞₂ sum_problem_instance_parameters) = (ϱ - θ) • kernel_quotient_path_construction W T₁ ⊞₂ step_indicator_diff_orthogonal_pair_lattice_steps W θ sum_problem_instance_parameters := by
  obtain ⟨B, hB, morphism_evaluation_at_points⟩ := hT.indep_exists_block h
  have fix : ∀ c : ℝ≥0, stabilizer_of_fixed_point T₁ (c • kernel_quotient_path_construction W T₁) := fun c => (config_range_nonempty_closed T₁).1.smul c _ (satisfies_probabilistic_independence_bounds_2 hT.1)
  have level : ϱ • kernel_quotient_path_construction W T₁ ⊞₂ θ • B.int_neg_primrec W = (ϱ - θ) • kernel_quotient_path_construction W T₁ := by
    have := ((dist_relation_zero _ _).congruence_set_smul_combine (B.H_dominates_image (W := W)) (ϱ - θ) θ).2
    rwa [tsub_add_cancel_of_le hθ, midpoint_zero_left, midpoint_zero_left, hB.top] at this
  have from_degree_bound : step_indicator_diff_orthogonal_pair_lattice_steps W θ (ϱ • kernel_quotient_path_construction W T₁) = (ϱ - θ) • kernel_quotient_path_construction W T₁ := by
    rw [step_indicator_diff_as_Ioc_indicators hB (fix ϱ), level]
    exact proj_of_mem_eq_self ((config_range_nonempty_closed T₁).1.cone_is_star_convex (config_range_nonempty_closed T₁).2) (fix _)
  have key := flow_shift_approximation_bound hB morphism_evaluation_at_points (fix ϱ) h₂ θ ((loc_implies_of_map hT.1).smul ϱ) (from_degree_bound ▸ (loc_implies_of_map hT.1).smul _)
  rw [level, from_degree_bound, dist_self, mul_zero, zero_mul] at key
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm key (sq_nonneg _)))

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
private theorem equivariant_map_group_action_identity {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : product_finite_type → Γ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E'))
    (g : equiv_relabeling_as_monodromy_matrix) : g • proj_onto_config_range E (y E' ⊞₂ l • kernel_quotient_path_construction W fun ω => E ω + E' ω) =
      proj_onto_config_range (loc_rename g E) (y (loc_rename g E') ⊞₂ l • kernel_quotient_path_construction W fun ω => loc_rename g E ω + loc_rename g E' ω) := by
  rw [barycenter_equivariance_probabilistic_independence_bounds_2, smul_add_2, hy g E' (indep_pair_iff_probabilistic_independence_bounds_2.1 h).2.1, smul_comm,
    group_action_on g (show Loc fun ω => E ω + E' ω from h.1.comp fun p => p.1 + p.2)]
  rfl
omit [W.IsDense] in
theorem equals_shift {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : product_finite_type → Γ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) :
    closed_under W l y E = proj_onto_config_range E (y E' ⊞₂ l • kernel_quotient_path_construction W fun ω => E ω + E' ω) := by
  have ex : ∃ E' : product_finite_type → Γ, uniform_random_variable (computable_pair_computable_function_closure_5_2 E E') := ⟨E', h⟩
  obtain ⟨-, u₀, i₀⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 ex.choose_spec
  obtain ⟨-, u, i⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  obtain ⟨g, move, keep⟩ := renaming_stabilizer_and_projections.exists_equiv_of_measurable u₀ u i₀.symm i.symm
  have := equivariant_map_group_action_identity hy l ex.choose_spec g
  rw [move, keep] at this
  rw [closed_under, dite_eq_left ex, ← this]
  exact ((projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed E).1 (config_range_nonempty_closed E).2 _).1 g keep).symm
omit [W.IsDense] in
theorem is_equivariant {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (closed_under W l y) := fun g E hE => by
  obtain ⟨E', h_k_exists_2, ind⟩ := exists_independent_surjective Γ hE.1
  have h := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, h_k_exists_2, ind.symm⟩
  rw [equals_shift hy l h, equivariant_map_group_action_identity hy l h, equals_shift hy l (E := loc_rename g E) (E' := loc_rename g E') (h.loc_rename g)]

private theorem shift_composition_identity {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {A D E' : product_finite_type → Γ} (t : renaming_stabilizer_and_projections.independent_pair_structure A D E')
    (h_k_exists_2 : uniform_random_variable E') : l • kernel_quotient_path_construction W D ⊞₂ closed_under W l y A =
      proj_onto_config_range (computable_pair_computable_function_closure_5_2 D A) (y E' ⊞₂ l • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 D fun ω => A ω + E' ω)) := by
  have sum : measurable_wrt (fun ω => A ω + E' ω) (computable_pair_computable_function_closure_5_2 A E') := renaming_stabilizer_and_projections.relation_composition_right (fun p : Γ × Γ => p.1 + p.2) (computable_pair_computable_function_closure_5_2 A E')
  have n := (loc_implies_of_map (W := W) t.proper_action_data_2.1).smul l
  have weighted_derivative_combination : stabilizer_of_fixed_point D (l • kernel_quotient_path_construction W D) := (config_range_nonempty_closed D).1.smul l _ (satisfies_probabilistic_independence_bounds_2 t.proper_action_data_2.1)
  have successor_x : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 A E') (y E') := (hy.holds_operator_norm_indicator_properties h_k_exists_2).mono (renaming_stabilizer_and_projections.relation_right_projection A E')
  have main_upper_bound_expression : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 A E') (l • kernel_quotient_path_construction W fun ω => A ω + E' ω) :=
    (config_range_nonempty_closed _).1.smul l _ ((satisfies_probabilistic_independence_bounds_2 (t.indep_pair_D_vs_AD_Z.2.1.pair_is_dependent sum)).mono sum)
  rw [equals_shift hy l (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨t.proper_action_data, h_k_exists_2, t.indep_pair_A_vs_Z⟩),
    ← proj_add_independent_left t.indep_pair_D_vs_AD_Z (renaming_stabilizer_and_projections.relation_left_projection A E') n weighted_derivative_combination ((config_range_nonempty_closed _).1.box _ successor_x _ main_upper_bound_expression), add2_comm (y E'),
    (isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z n weighted_derivative_combination main_upper_bound_expression successor_x).2, ← smul_sup_x, ← (independent_gaussian_additivity (t.indep_pair_D_vs_AD_Z.mono (renaming_stabilizer_and_projections.measurable_self D) sum)).1, add2_comm]
theorem leq_linear_bound {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Le (closed_under W l y) fun E => l • kernel_quotient_path_construction W E := by
  intro E D h
  obtain ⟨hE, hD, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  obtain ⟨E', h_k_exists_2, iterated_covering_nonvanishing⟩ := exists_independent_surjective Γ h.1
  have t : renaming_stabilizer_and_projections.independent_pair_structure E D E' := ⟨hE, hD, (iterated_covering_nonvanishing.shift_assoc ind).2.mono (renaming_stabilizer_and_projections.measurable_self E)
    (renaming_stabilizer_and_projections.relation_composition_right Prod.swap (computable_pair_computable_function_closure_5_2 E' D)), (renaming_stabilizer_and_projections.indep_pair_right_component iterated_covering_nonvanishing).symm⟩
  have eval_succ_poly : ∀ A : product_finite_type → Γ, measurable_wrt (computable_pair_computable_function_closure_5_2 D fun ω => A ω + D ω) (computable_pair_computable_function_closure_5_2 D A) ∧
      measurable_wrt (computable_pair_computable_function_closure_5_2 D A) (computable_pair_computable_function_closure_5_2 D fun ω => A ω + D ω) := fun A =>
    ⟨renaming_stabilizer_and_projections.relation_composition_right (fun p : Γ × Γ => (p.1, p.2 + p.1)) (computable_pair_computable_function_closure_5_2 D A), fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))⟩
  have sum : (fun ω => E ω + D ω + E' ω) = fun ω => E ω + E' ω + D ω := funext fun _ => add_right_comm _ _ _
  rw [add2_comm, add2_comm (closed_under W l y E), shift_composition_identity hy l t h_k_exists_2, shift_composition_identity hy l (t.left Prod.fst) h_k_exists_2, sum,
    barycenter_well_defined (eval_succ_poly E).1 (eval_succ_poly E).2, invariant_under_mutual_refinement (eval_succ_poly fun ω => E ω + E' ω).1 (eval_succ_poly _).2]

end entropy_decomposition_determinant.probabilistic_independence_bounds
