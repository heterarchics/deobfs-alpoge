module

public import Proofs.probabilistic_independence_bounds_5
import Proofs.stochastic_independence
import Proofs.coordinate_projection_lattice

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ Δ Θ : Type}

open Classical in
def step_indicator_diff_orthogonal_pair_lattice_steps (θ : ℝ≥0) (u : W.M.F) : W.M.F :=
  if h : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u then preserves_truncation (coordinate_projection_probabilistic_independence_bounds h.choose) (u ⊞₂ θ • indexed_module_construction W h.choose) else u

open Classical in
def meet_ladder [Fintype Γ] [AddCommGroup Γ] (l : ℝ≥0) (y : (product_finite_type → Γ) → W.M.F) (E : product_finite_type → Γ) : W.M.F :=
  if h : ∃ E' : product_finite_type → Γ, uniform_random_variable (shifted_pair E E') then
    preserves_truncation E (y h.choose ⊞₂ l • kernel_quotient_path_construction W fun ω => E ω + h.choose ω) else 0

variable {W}

private theorem kernel_equiv_preserves_relation {Γ' Δ' : Type} {Z : product_finite_type → Γ'} {Z' : product_finite_type → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') {y : W.M.F} : stabilizer_of_coloring Z y ↔ stabilizer_of_coloring Z' y :=
  ⟨fun hy => stabilizer_of_coloring.mono hy fun _ _ e => Setoid.ker_def.1 (h.ge (Setoid.ker_def.2 e)),
    fun hy => stabilizer_of_coloring.mono hy fun _ _ e => Setoid.ker_def.1 (h.le (Setoid.ker_def.2 e))⟩

private theorem kernel_equiv_preserves_convolution {Γ' Δ' : Type} {Z : product_finite_type → Γ'} {Z' : product_finite_type → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') (v : W.M.F) : preserves_truncation Z v = preserves_truncation Z' v :=
  congrArg (katet_metric_space.proj · v) (Set.ext fun _ => kernel_equiv_preserves_relation h)

private theorem group_action_preserves_entropy (g : equiv_relabeling_as_monodromy_matrix) (x : W.M.F) : norm_from_origin (g • x) = norm_from_origin x := by
  have h0 := scalar_mul_commute_probabilistic_independence_bounds W g 0 (0 : W.M.F)
  simp only [normed_smul_metric_space.zero_smul'] at h0
  simpa [norm_from_origin, h0] using _root_.dist_smul g x (0 : W.M.F)

private theorem meas_union_add {I J : Finset pair_index_type_entropy_decomposition_determinant} {x y : W.M.F} (hx : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) x)
    (hy : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds J) y) : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) (x ⊞₂ y) := fun g hg => by
  rw [smul_add_distributive, stabilizer_of_coloring.mono hx (coordinate_projection_support.box_x_y_mutual_relation Finset.subset_union_left) g hg,
    stabilizer_of_coloring.mono hy (coordinate_projection_support.box_x_y_mutual_relation Finset.subset_union_right) g hg]

private theorem meas_implies {I : Finset pair_index_type_entropy_decomposition_determinant} {x : W.M.F} (hx : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) x) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x :=
  stabilizer_of_coloring.indep_implies_determined hx (coordinate_projection_support.depends_on_projection I)

private theorem meas_set_is {Γ' : Type} (Z : product_finite_type → Γ') : closed_convex_nonempty {y : W.M.F | stabilizer_of_coloring Z y} :=
  convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1 (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).2

private theorem meas_scalar_mul {Z : product_finite_type → Δ} {x : W.M.F} (hx : stabilizer_of_coloring Z x) (c : ℝ≥0) : stabilizer_of_coloring Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

private theorem euclidean_realization_existence [Fintype Γ] {T₁ : product_finite_type → Γ} {Z : product_finite_type → Δ} (hT : uniform_random_variable T₁)
    (h : Indep T₁ Z) : ∃ (g : equiv_relabeling_as_monodromy_matrix) (I J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J ∧
      kernel_quotient_path_construction W T₁ = g • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) ∧ (∀ u : W.M.F, stabilizer_of_coloring T₁ u → stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) (g⁻¹ • u)) ∧
      ∀ u : W.M.F, stabilizer_of_coloring Z u → stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds J) (g⁻¹ • u) := by
  obtain ⟨B, hB, one_point_weighted_sum_probabilistic_independence_bounds⟩ := uniform_random_variable.indep_implies_exists_basis hT h
  have hZ' : (partition_block.identity_basis B.I).is_compatible_with (loc_action B.g⁻¹ Z) := by
    rw [← independent_family_measure.move_inverse_eq_default B]
    exact independent_family_measure.preserved_under_move_independent_family_measure_3 one_point_weighted_sum_probabilistic_independence_bounds _
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hZ'.1
  refine ⟨B.g, B.I, J \ B.I, Finset.disjoint_sdiff, by rw [← partition_block.Is.top hB, partition_block.top_eq_g_smul],
    fun u hu => stabilizer_of_coloring.mono (stabilizer_of_coloring.smul hu _)
      (coordinate_projection_support.depends_on_implies_order (independent_family_measure.is_implies_depends_on_independent_family_measure_3 ?_)),
    fun u hu => stabilizer_of_coloring.mono (stabilizer_of_coloring.smul hu _) (coordinate_projection_support.depends_on_implies_order (depends_on_iff_ker_partition.2 ?_))⟩
  · rw [← independent_family_measure.move_inverse_eq_default B]
    exact independent_family_measure.is_preserved_under_move hB _
  · show rescaled_eta (J \ B.I) ≤ _
    rw [sdiff_eq_sup]
    exact sup_le (depends_on_iff_ker_partition.1 left_kernel_of_one_minus_eps) hZ'.2

private theorem equiv_group_action_commute [Fintype Γ] [AddCommGroup Γ] {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y)
    (l : ℝ≥0) {E E' : product_finite_type → Γ} (h : uniform_random_variable (shifted_pair E E')) (g : equiv_relabeling_as_monodromy_matrix) :
    g • preserves_truncation E (y E' ⊞₂ l • kernel_quotient_path_construction W fun ω => E ω + E' ω) =
      preserves_truncation (loc_action g E) (y (loc_action g E') ⊞₂ l • kernel_quotient_path_construction W fun ω => loc_action g E ω + loc_action g E' ω) := by
  have hloc : Loc (fun ω => E ω + E' ω) := Loc.comp h.1 fun p : Γ × Γ => p.1 + p.2
  rw [barycenter_equivariance_probabilistic_independence_bounds_3, smul_add_distributive, hy g E' (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.1, smul_comm g l, W_equivariance g hloc]
  rfl

private theorem sigma_algebra_equality {Δ' Γ' Γ'' : Type} {D : product_finite_type → Δ'} {f : product_finite_type → Γ'} {f' : product_finite_type → Γ''}
    (h : ∀ ω ω', D ω = D ω' → (f ω = f ω' ↔ f' ω = f' ω')) :
    measurable_wrt (shifted_pair D f) (shifted_pair D f') ∧ measurable_wrt (shifted_pair D f') (shifted_pair D f) := by
  constructor <;> intro ω ω' he <;> simp only [shifted_pair, Prod.mk.injEq] at he ⊢ <;>
    exact ⟨he.1, by simpa [h ω ω' he.1] using he.2⟩

variable [W.IsDense]

private theorem flow_on_measurable_element {I : Finset pair_index_type_entropy_decomposition_determinant} {u : W.M.F} (hu : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) u) (θ : ℝ≥0) :
    step_indicator_diff_orthogonal_pair_lattice_steps W θ u = preserves_truncation (coordinate_projection_probabilistic_independence_bounds I) (u ⊞₂ θ • indexed_module_construction W I) := by
  have h : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u := ⟨I, hu⟩
  simpa only [step_indicator_diff_orthogonal_pair_lattice_steps, h, ↓reduceDIte] using
    coordinate_projection_support.projection_independent_of_index_set (meas_implies h.choose_spec) (meas_implies hu) θ

theorem flow_commutes_with_group_action_probabilistic_independence_bounds_3 (g : equiv_relabeling_as_monodromy_matrix) {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) (θ : ℝ≥0) :
    g • step_indicator_diff_orthogonal_pair_lattice_steps W θ u = step_indicator_diff_orthogonal_pair_lattice_steps W θ (g • u) := by
  obtain ⟨I₀, h₀⟩ := hu
  obtain ⟨I₁, -, hg⟩ := independent_family_measure.finite_support_union (independent_family_measure.reindex_is_local I₀) g
  have gj_nonneg : Renaming (g : Equiv.Perm product_finite_type) (I₀ ∪ I₁) := hg.mono Finset.subset_union_right
  have u_in_recurrence : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ I₁)) u := stabilizer_of_coloring.mono h₀ (coordinate_projection_support.box_x_y_mutual_relation Finset.subset_union_left)
  have existence_of_differentiable_determinant_function : Setoid.ker (loc_action g (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ I₁))) = Setoid.ker (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ I₁)) :=
    (Renaming.renaming_fixes_support_sets gj_nonneg).1
  rw [flow_on_measurable_element u_in_recurrence, flow_on_measurable_element ((kernel_equiv_preserves_relation existence_of_differentiable_determinant_function).1 (stabilizer_of_coloring.smul u_in_recurrence g)),
    barycenter_equivariance_probabilistic_independence_bounds_3, smul_add_distributive, smul_comm g θ, coordinate_projection_support.renaming_fixes_coordinate_projection_support gj_nonneg, kernel_equiv_preserves_convolution existence_of_differentiable_determinant_function]

theorem eq_G_minus {B : partition_block} {T : product_finite_type → Γ} (hB : B.Is T) {u : W.M.F} (hu : stabilizer_of_coloring T u) (θ : ℝ≥0) :
    step_indicator_diff_orthogonal_pair_lattice_steps W θ u = preserves_truncation T (u ⊞₂ θ • B.tag_negate W) := by
  have existence_of_differentiable_determinant_function : Setoid.ker (loc_action B.g (coordinate_projection_probabilistic_independence_bounds B.I)) = Setoid.ker T := hB.symm
  have boolean_component_weight : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds B.I) (B.g⁻¹ • u) := by
    simpa [loc_action, Equiv.Perm.inv_def, Function.comp_assoc] using
      stabilizer_of_coloring.smul ((kernel_equiv_preserves_relation existence_of_differentiable_determinant_function).2 hu) B.g⁻¹
  rw [← smul_inv_smul B.g u, ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 B.g ⟨B.I, boolean_component_weight⟩ θ, flow_on_measurable_element boolean_component_weight, barycenter_equivariance_probabilistic_independence_bounds_3, smul_add_distributive,
    smul_comm B.g θ, kernel_equiv_preserves_convolution existence_of_differentiable_determinant_function]
  rfl

theorem flow_is_contraction {u u' : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) (hu' : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u') (θ : ℝ≥0) :
    dist (step_indicator_diff_orthogonal_pair_lattice_steps W θ u) (step_indicator_diff_orthogonal_pair_lattice_steps W θ u') ≤ dist u u' := by
  obtain ⟨⟨I, hI⟩, ⟨I', hI'⟩⟩ := And.intro hu hu'
  rw [flow_on_measurable_element (I := I ∪ I') (stabilizer_of_coloring.mono hI (coordinate_projection_support.box_x_y_mutual_relation Finset.subset_union_left)),
    flow_on_measurable_element (I := I ∪ I') (stabilizer_of_coloring.mono hI' (coordinate_projection_support.box_x_y_mutual_relation Finset.subset_union_right))]
  refine ((proj_is_lipschitz_one (meas_set_is (coordinate_projection_probabilistic_independence_bounds (I ∪ I')))).dist_le_mul _ _).trans ?_
  simpa using op_lipschitz u (θ • indexed_module_construction W (I ∪ I')) u' (θ • indexed_module_construction W (I ∪ I'))

theorem flow_preserves_measurability {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {u : W.M.F} (hu : stabilizer_of_coloring Z u) (θ : ℝ≥0) :
    stabilizer_of_coloring Z (step_indicator_diff_orthogonal_pair_lattice_steps W θ u) := by
  intro g hg
  rw [flow_commutes_with_group_action_probabilistic_independence_bounds_3 g (stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hu one_point_weighted_sum_probabilistic_independence_bounds) θ, hu g hg]

theorem flow_near_additivity_bound [Fintype Γ] {T₁ : product_finite_type → Γ} {Z : product_finite_type → Δ} (hT : uniform_random_variable T₁) (h : Indep T₁ Z)
    {u₁ sum_problem_instance_parameters : W.M.F} (h₁ : stabilizer_of_coloring T₁ u₁) (h₂ : stabilizer_of_coloring Z sum_problem_instance_parameters) (θ : ℝ≥0) (n₁ : is_nonpositive_on_special_set u₁)
    (n₁' : is_nonpositive_on_special_set (step_indicator_diff_orthogonal_pair_lattice_steps W θ u₁)) : dist (step_indicator_diff_orthogonal_pair_lattice_steps W θ (u₁ ⊞₂ sum_problem_instance_parameters)) (step_indicator_diff_orthogonal_pair_lattice_steps W θ u₁ ⊞₂ step_indicator_diff_orthogonal_pair_lattice_steps W θ sum_problem_instance_parameters) ^ 2 ≤
      2 * (norm_from_origin u₁ + θ * √(H T₁)) * norm_from_origin (proj_onto_set (step_indicator_diff_orthogonal_pair_lattice_steps W θ sum_problem_instance_parameters)) := by
  obtain ⟨g, I, J, hd, hF, hI, left_kernel_of_one_minus_eps⟩ := euclidean_realization_existence (W := W) hT h
  obtain ⟨v₁, rfl⟩ := MulAction.surjective g u₁
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g sum_problem_instance_parameters
  have t₁ : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) v₁ := by simpa only [inv_smul_smul] using hI _ h₁
  have t₂ : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds J) v₂ := by simpa only [inv_smul_smul] using left_kernel_of_one_minus_eps _ h₂
  have hu' : is_nonpositive_on_special_set v₁ := by simpa only [inv_smul_smul] using is_nonpositive_on_special_set.g n₁ g⁻¹
  have hc' : is_nonpositive_on_special_set (step_indicator_diff_orthogonal_pair_lattice_steps W θ v₁) := by
    simpa only [← flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ⟨_, t₁⟩ θ, inv_smul_smul] using is_nonpositive_on_special_set.g n₁' g⁻¹
  rw [← smul_add_distributive, ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ⟨_, meas_union_add t₁ t₂⟩ θ, ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ⟨_, t₁⟩ θ, ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ⟨_, t₂⟩ θ,
    ← smul_add_distributive, _root_.dist_smul, (projection_idempotent_invariant _ _).1, group_action_preserves_entropy, flow_on_measurable_element (meas_union_add t₁ t₂),
    flow_on_measurable_element t₁, flow_on_measurable_element t₂]
  rw [flow_on_measurable_element t₁] at hc'
  have hn : norm_from_origin (indexed_module_construction W I) = √(H T₁) := by
    rw [(antipodal_properties (pairing_holds I)).1, ← group_action_preserves_entropy g, ← hF, ← norm_sq_W_eq_H (W := W) hT.1,
      Real.sqrt_sq (show 0 ≤ norm_from_origin (kernel_quotient_path_construction W T₁) from dist_nonneg)]
  have hx : dist (v₁ ⊞₂ θ • indexed_module_construction W I) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I) (v₁ ⊞₂ θ • indexed_module_construction W I)) ≤
      norm_from_origin v₁ + θ * √(H T₁) := by
    refine (proj_minimizes_distance_convex_geometry_busemann (meas_set_is (coordinate_projection_probabilistic_independence_bounds I)) _ t₁).trans ?_
    rw [dist_comm, dist_op_right, norm_smul_nnreal, hn]
    linarith [show 0 ≤ norm_from_origin v₁ from dist_nonneg]
  refine (coordinate_projection_support.rounding_split_error_bound hd (meas_implies t₁) (meas_implies t₂) θ hu' hc').trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx two_pos.le) dist_nonneg

theorem flow_shift_identity [Fintype Γ] {T₁ : product_finite_type → Γ} {Z : product_finite_type → Δ} (hT : uniform_random_variable T₁) (h : Indep T₁ Z)
    {sum_problem_instance_parameters : W.M.F} (h₂ : stabilizer_of_coloring Z sum_problem_instance_parameters) {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) :
    step_indicator_diff_orthogonal_pair_lattice_steps W θ (ϱ • kernel_quotient_path_construction W T₁ ⊞₂ sum_problem_instance_parameters) = (ϱ - θ) • kernel_quotient_path_construction W T₁ ⊞₂ step_indicator_diff_orthogonal_pair_lattice_steps W θ sum_problem_instance_parameters := by
  obtain ⟨g, I, J, hd, hF, -, left_kernel_of_one_minus_eps⟩ := euclidean_realization_existence (W := W) hT h
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g sum_problem_instance_parameters
  obtain ⟨d, rfl⟩ : ∃ d, ϱ = d + θ := ⟨ϱ - θ, (tsub_add_cancel_of_le hθ).symm⟩
  have hloc := independent_family_measure.reindex_is_local I
  have hfix : ∀ c : ℝ≥0, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) (c • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) := fun c g hg => by
    rw [scalar_mul_commute_probabilistic_independence_bounds, W_Z_satisfies_predicate hloc g hg]
  have opaque_X_property_from_group_data : ∀ c : ℝ≥0, is_nonpositive_on_special_set (c • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) := is_nonpositive_on_special_set.smul (loc_implies_of_construction hloc)
  have t₂ : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds J) v₂ := by simpa only [inv_smul_smul] using left_kernel_of_one_minus_eps _ h₂
  have t := meas_union_add (hfix (d + θ)) t₂
  have hw : (d + θ) • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) ⊞₂ θ • indexed_module_construction W I = d • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) := by
    have e := (valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility (pairing_holds I)
      (show valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) 0 by simp [normed_smul_metric_space.valid_params_probabilistic_independence_bounds]) d θ).2
    simpa only [op_commutativity (0 : W.M.F), op_zero_right] using e
  have hw' : preserves_truncation (coordinate_projection_probabilistic_independence_bounds I) ((d + θ) • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) ⊞₂ θ • indexed_module_construction W I) = d • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) := by
    rw [hw]; exact proj_of_mem_eq_self (meas_set_is (coordinate_projection_probabilistic_independence_bounds I)) (hfix d)
  have key := coordinate_projection_support.rounding_split_error_bound hd (meas_implies (hfix (d + θ))) (meas_implies t₂) θ (opaque_X_property_from_group_data _)
    (by rw [hw']; exact opaque_X_property_from_group_data d)
  rw [hw', hw, dist_self, mul_zero, zero_mul] at key
  have e := eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm key (sq_nonneg _)))
  have e₁ : ∀ c : ℝ≥0, c • kernel_quotient_path_construction W T₁ = g • (c • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) := fun c => by rw [hF, scalar_mul_commute_probabilistic_independence_bounds]
  rw [add_tsub_cancel_right, e₁, e₁, ← smul_add_distributive, ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ⟨_, t⟩ θ, ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ⟨_, t₂⟩ θ, ← smul_add_distributive,
    flow_on_measurable_element t, flow_on_measurable_element t₂, e]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem equiv_map_expansion {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : product_finite_type → Γ}
    (h : uniform_random_variable (shifted_pair E E')) : meet_ladder W l y E = preserves_truncation E (y E' ⊞₂ l • kernel_quotient_path_construction W fun ω => E ω + E' ω) := by
  have hex : ∃ E', uniform_random_variable (shifted_pair E E') := ⟨E', h⟩
  rw [meet_ladder, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, h_k_exists_2, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  obtain ⟨-, h_disjoint_surj_4, hI₀⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hex.choose_spec
  obtain ⟨g, hg, h_witt_in_filter⟩ := renaming_stabilizer_and_projections.equiv_basis_exists h_disjoint_surj_4 h_k_exists_2 (Indep.symm hI₀) (Indep.symm hI)
  have key := equiv_group_action_commute hy l hex.choose_spec g
  obtain ⟨hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := common_fixed_set_nonempty_closed (X := W.M.F) {g | loc_action g E = E}
  have hfix : stabilizer_of_coloring E (preserves_truncation E (y hex.choose ⊞₂ l • kernel_quotient_path_construction W fun ω => E ω + hex.choose ω)) :=
    (projection_properties_probabilistic_independence_bounds_3 hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _).1
  rw [hg, h_witt_in_filter] at key
  rw [← key, hfix g h_witt_in_filter]

omit [W.IsDense] in
theorem transformed_map_is_equiv {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (meet_ladder W l y) := by
  intro g E hE
  obtain ⟨E', h_k_exists_2, hI⟩ := exists_independent_rename Γ hE.1
  have h : uniform_random_variable (shifted_pair E E') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, h_k_exists_2, Indep.symm hI⟩
  have hg : uniform_random_variable (shifted_pair (loc_action g E) (loc_action g E')) := uniform_random_variable.loc_action h g
  rw [equiv_map_expansion hy l h, equiv_map_expansion hy l hg, equiv_group_action_commute hy l h g]

private theorem convolution_decomposition_with_independent {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {C D E'' : product_finite_type → Γ}
    (hC : uniform_random_variable C) (hD : uniform_random_variable D) (hE : uniform_random_variable E'') (h₁ : Indep E'' (shifted_pair D C)) (h₂ : Indep D C) :
    (l • kernel_quotient_path_construction W D) ⊞₂ meet_ladder W l y C =
      preserves_truncation (shifted_pair D C) (y E'' ⊞₂ l • kernel_quotient_path_construction W (shifted_pair D fun ω => C ω + E'' ω)) := by
  have indep_mono_3 : Indep D (shifted_pair C E'') := Indep.mono (Indep.associativity_x h₁ h₂).2
    (fun _ _ h => h) (fun _ _ h => by simp_all [shifted_pair])
  have hp : uniform_random_variable (shifted_pair C E'') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hC, hE, Indep.symm
    (Indep.mono h₁ (fun _ _ h => h) (fun _ _ h => by simp_all [shifted_pair]))⟩
  have hS : measurable_wrt (fun ω => C ω + E'' ω) (shifted_pair C E'') := fun _ _ h => by simp_all [shifted_pair]
  have hxD : is_nonpositive_on_special_set (l • kernel_quotient_path_construction W D) := fun p hp => by
    rw [inner_smul_left_nnreal]; exact mul_nonpos_of_nonneg_of_nonpos l.2 (loc_implies_of_construction hD.1 p hp)
  have nat_degree_eq_d := meas_scalar_mul (W_Z_satisfies_predicate (W := W) hD.1) l
  have h_witness_67 : stabilizer_of_coloring (shifted_pair C E'') (y E'') :=
    stabilizer_of_coloring.mono (fun g hg => by rw [hy g E'' hE, hg]) (fun _ _ h => by simp_all [shifted_pair])
  have in_tsch_eval : stabilizer_of_coloring (shifted_pair C E'') (l • kernel_quotient_path_construction W fun ω => C ω + E'' ω) :=
    stabilizer_of_coloring.mono (meas_scalar_mul (W_Z_satisfies_predicate (Loc.comp hp.1 fun q : Γ × Γ => q.1 + q.2)) l) hS
  rw [equiv_map_expansion hy l hp, ← (projection_commutes_with_addition indep_mono_3 (fun _ _ h => by simp_all [shifted_pair]) hxD
    nat_degree_eq_d fun g hg => by rw [smul_add_distributive, h_witness_67 g hg, in_tsch_eval g hg]), op_commutativity (y E''),
    (dist_add_indep_eq indep_mono_3 hxD nat_degree_eq_d in_tsch_eval h_witness_67).2, op_commutativity,
    ← normed_smul_metric_space.smul_dist_add, (indep_pair_map_add_and_orthogonal (Indep.mono indep_mono_3 (fun _ _ h => h) hS)).1]

theorem convolution_leq_scaled {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) :
    Le (meet_ladder W l y) fun E => l • kernel_quotient_path_construction W E := by
  intro A D h
  obtain ⟨hA, hD, hAD⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  obtain ⟨E'', hE, hI⟩ := exists_independent_rename Γ h.1
  obtain ⟨hB, hBD⟩ : uniform_random_variable (fun ω => A ω + D ω) ∧ Indep (fun ω => A ω + D ω) D :=
    Indep.rel_update hA hAD (fun d => Equiv.addRight d)
  show (meet_ladder W l y fun ω => A ω + D ω) ⊞₂ l • kernel_quotient_path_construction W D = meet_ladder W l y A ⊞₂ l • kernel_quotient_path_construction W D
  rw [op_commutativity _ (l • kernel_quotient_path_construction W D), op_commutativity (meet_ladder W l y A), convolution_decomposition_with_independent hy l hA hD hE
      (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [shifted_pair])) (Indep.symm hAD),
    convolution_decomposition_with_independent hy l hB hD hE (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [shifted_pair]))
      (Indep.symm hBD),
    barycenter_eq_of_equivalent (sigma_algebra_equality fun ω ω' hd => by rw [hd, add_left_inj]).1
      (sigma_algebra_equality fun ω ω' hd => by rw [hd, add_left_inj]).2,
    W_eq_of_mutual_equiv (sigma_algebra_equality fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).1
      (sigma_algebra_equality fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).2]

end entropy_decomposition_determinant.probabilistic_independence_bounds
