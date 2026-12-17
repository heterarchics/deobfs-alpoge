module

public import Proofs.probabilistic_independence_bounds_6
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
def predicate_monotone_in_radius_v2 (θ : ℝ≥0) (u : W.M.F) : W.M.F :=
  if h : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u then preserves_truncation (coordinate_projection_probabilistic_independence_bounds h.choose) (u ⊞₂ θ • indexed_module_construction W h.choose) else u

open Classical in
def meet_ladder [Fintype Γ] [AddCommGroup Γ] (l : ℝ≥0) (y : (saturation_set → Γ) → W.M.F) (E : saturation_set → Γ) : W.M.F :=
  if h : ∃ E' : saturation_set → Γ, proper_analytic_action_data (pair_height_add E E') then
    preserves_truncation E (y h.choose ⊞₂ l • gamma_condition W fun ω => E ω + h.choose ω) else 0

variable {W}

private theorem kernel_equiv_preserves_relation {Γ' Δ' : Type} {Z : saturation_set → Γ'} {Z' : saturation_set → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') {y : W.M.F} : stabilizer_of_coloring Z y ↔ stabilizer_of_coloring Z' y :=
  ⟨fun hy => stabilizer_of_coloring.mono hy fun _ _ e => Setoid.ker_def.1 (h.ge (Setoid.ker_def.2 e)),
    fun hy => stabilizer_of_coloring.mono hy fun _ _ e => Setoid.ker_def.1 (h.le (Setoid.ker_def.2 e))⟩

private theorem kernel_equiv_preserves_convolution {Γ' Δ' : Type} {Z : saturation_set → Γ'} {Z' : saturation_set → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') (v : W.M.F) : preserves_truncation Z v = preserves_truncation Z' v :=
  congrArg (katet_metric_space.proj · v) (Set.ext fun _ => kernel_equiv_preserves_relation h)

private theorem group_action_preserves_entropy (g : equiv_relabeling_as_monodromy_matrix) (x : W.M.F) : p_adic_norm_formula (g • x) = p_adic_norm_formula x := by
  have h0 := scalar_mul_commute_probabilistic_independence_bounds W g 0 (0 : W.M.F)
  simp only [normed_smul_metric_space.zero_smul'] at h0
  simpa [p_adic_norm_formula, h0] using _root_.dist_smul g x (0 : W.M.F)

private theorem meas_union_add {I J : Finset pair_index_type_entropy_decomposition_determinant} {x y : W.M.F} (hx : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) x)
    (hy : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds J) y) : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) (x ⊞₂ y) := fun g hg => by
  rw [smul_add_distributive, stabilizer_of_coloring.mono hx (coordinate_projection_support.depends_on_implies_membership Finset.subset_union_left) g hg,
    stabilizer_of_coloring.mono hy (coordinate_projection_support.depends_on_implies_membership Finset.subset_union_right) g hg]

private theorem meas_implies {I : Finset pair_index_type_entropy_decomposition_determinant} {x : W.M.F} (hx : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) x) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x :=
  stabilizer_of_coloring.indep_implies_determined hx (coordinate_projection_support.depends_on_projection I)

private theorem fiber_measurable_sieve_projection_bounds {Γ' : Type} (Z : saturation_set → Γ') : closed_convex_nonempty {y : W.M.F | stabilizer_of_coloring Z y} :=
  convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1 (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).2

private theorem meas_scalar_mul {Z : saturation_set → Δ} {x : W.M.F} (hx : stabilizer_of_coloring Z x) (c : ℝ≥0) : stabilizer_of_coloring Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

private theorem euclidean_realization_existence [Fintype Γ] {T₁ : saturation_set → Γ} {Z : saturation_set → Δ} (hT : proper_analytic_action_data T₁)
    (h : Indep T₁ Z) : ∃ (g : equiv_relabeling_as_monodromy_matrix) (I J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J ∧
      gamma_condition W T₁ = g • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) ∧ (∀ u : W.M.F, stabilizer_of_coloring T₁ u → stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) (g⁻¹ • u)) ∧
      ∀ u : W.M.F, stabilizer_of_coloring Z u → stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds J) (g⁻¹ • u) := by
  obtain ⟨B, hB, one_point_weighted_sum_probabilistic_independence_bounds⟩ := proper_analytic_action_data.dep_surjective_index hT h
  have hZ' : (partition_block.image_finset_under_embedding_dense_module_evaluation B.I).is_compatible_with (loc_action B.g⁻¹ Z) := by
    rw [← independent_family_measure.move_inverse_eq_default B]
    exact independent_family_measure.preserved_under_move_independent_family_measure_3 one_point_weighted_sum_probabilistic_independence_bounds _
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hZ'.1
  refine ⟨B.g, B.I, J \ B.I, Finset.disjoint_sdiff, by rw [← partition_block.Is.top hB, partition_block.top_eq_g_smul],
    fun u hu => stabilizer_of_coloring.mono (stabilizer_of_coloring.smul hu _)
      (coordinate_projection_support.depends_on_implies_order (independent_family_measure.is_implies_depends_on_independent_family_measure_3 ?_)),
    fun u hu => stabilizer_of_coloring.mono (stabilizer_of_coloring.smul hu _) (coordinate_projection_support.depends_on_implies_order (depends_on_iff_ker_partition.2 ?_))⟩
  · rw [← independent_family_measure.move_inverse_eq_default B]
    exact independent_family_measure.is_preserved_under_move hB _
  · show submodule_family_from_aux (J \ B.I) ≤ _
    rw [sdiff_eq_sup]
    exact sup_le (depends_on_iff_ker_partition.1 left_kernel_of_one_minus_eps) hZ'.2

private theorem equiv_group_action_commute [Fintype Γ] [AddCommGroup Γ] {y : (saturation_set → Γ) → W.M.F} (hy : Eqv y)
    (l : ℝ≥0) {E E' : saturation_set → Γ} (h : proper_analytic_action_data (pair_height_add E E')) (g : equiv_relabeling_as_monodromy_matrix) :
    g • preserves_truncation E (y E' ⊞₂ l • gamma_condition W fun ω => E ω + E' ω) =
      preserves_truncation (loc_action g E) (y (loc_action g E') ⊞₂ l • gamma_condition W fun ω => loc_action g E ω + loc_action g E' ω) := by
  have hloc : Loc (fun ω => E ω + E' ω) := Loc.comp h.1 fun p : Γ × Γ => p.1 + p.2
  rw [barycenter_equivariance_probabilistic_independence_bounds_3, smul_add_distributive, hy g E' (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.1, smul_comm g l, W_equivariance g hloc]
  rfl

private theorem sigma_algebra_equality {Δ' Γ' Γ'' : Type} {D : saturation_set → Δ'} {f : saturation_set → Γ'} {f' : saturation_set → Γ''}
    (h : ∀ ω ω', D ω = D ω' → (f ω = f ω' ↔ f' ω = f' ω')) :
    measurable_wrt (pair_height_add D f) (pair_height_add D f') ∧ measurable_wrt (pair_height_add D f') (pair_height_add D f) := by
  constructor <;> intro ω ω' he <;> simp only [pair_height_add, Prod.mk.injEq] at he ⊢ <;>
    exact ⟨he.1, by simpa [h ω ω' he.1] using he.2⟩

variable [W.IsDense]

private theorem flow_on_measurable_element {I : Finset pair_index_type_entropy_decomposition_determinant} {u : W.M.F} (hu : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) u) (θ : ℝ≥0) :
    predicate_monotone_in_radius_v2 W θ u = preserves_truncation (coordinate_projection_probabilistic_independence_bounds I) (u ⊞₂ θ • indexed_module_construction W I) := by
  have h : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u := ⟨I, hu⟩
  simpa only [predicate_monotone_in_radius_v2, h, ↓reduceDIte] using
    coordinate_projection_support.projection_independent_of_index_set (meas_implies h.choose_spec) (meas_implies hu) θ

theorem flow_commutes_with_group_action_probabilistic_independence_bounds_3 (g : equiv_relabeling_as_monodromy_matrix) {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) (θ : ℝ≥0) :
    g • predicate_monotone_in_radius_v2 W θ u = predicate_monotone_in_radius_v2 W θ (g • u) := by
  obtain ⟨I₀, h₀⟩ := hu
  obtain ⟨I₁, -, hg⟩ := independent_family_measure.finite_support_union (independent_family_measure.reindex_is_local I₀) g
  have gj_nonneg : Renaming (g : Equiv.Perm saturation_set) (I₀ ∪ I₁) := hg.mono Finset.subset_union_right
  have u_in_recurrence : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ I₁)) u := stabilizer_of_coloring.mono h₀ (coordinate_projection_support.depends_on_implies_membership Finset.subset_union_left)
  have existence_of_differentiable_determinant_function : Setoid.ker (loc_action g (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ I₁))) = Setoid.ker (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ I₁)) :=
    (Renaming.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2 gj_nonneg).1
  rw [flow_on_measurable_element u_in_recurrence, flow_on_measurable_element ((kernel_equiv_preserves_relation existence_of_differentiable_determinant_function).1 (stabilizer_of_coloring.smul u_in_recurrence g)),
    barycenter_equivariance_probabilistic_independence_bounds_3, smul_add_distributive, smul_comm g θ, coordinate_projection_support.renaming_fixes_coordinate_projection_support gj_nonneg, kernel_equiv_preserves_convolution existence_of_differentiable_determinant_function]

theorem eq_G_minus {B : partition_block} {T : saturation_set → Γ} (hB : B.Is T) {u : W.M.F} (hu : stabilizer_of_coloring T u) (θ : ℝ≥0) :
    predicate_monotone_in_radius_v2 W θ u = preserves_truncation T (u ⊞₂ θ • B.neg_2 W) := by
  have existence_of_differentiable_determinant_function : Setoid.ker (loc_action B.g (coordinate_projection_probabilistic_independence_bounds B.I)) = Setoid.ker T := hB.symm
  have boolean_component_weight : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds B.I) (B.g⁻¹ • u) := by
    simpa [loc_action, Equiv.Perm.inv_def, Function.comp_assoc] using
      stabilizer_of_coloring.smul ((kernel_equiv_preserves_relation existence_of_differentiable_determinant_function).2 hu) B.g⁻¹
  rw [← smul_inv_smul B.g u, ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 B.g ⟨B.I, boolean_component_weight⟩ θ, flow_on_measurable_element boolean_component_weight, barycenter_equivariance_probabilistic_independence_bounds_3, smul_add_distributive,
    smul_comm B.g θ, kernel_equiv_preserves_convolution existence_of_differentiable_determinant_function]
  rfl

theorem flow_is_contraction {u u' : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) (hu' : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u') (θ : ℝ≥0) :
    dist (predicate_monotone_in_radius_v2 W θ u) (predicate_monotone_in_radius_v2 W θ u') ≤ dist u u' := by
  obtain ⟨⟨I, hI⟩, ⟨I', hI'⟩⟩ := And.intro hu hu'
  rw [flow_on_measurable_element (I := I ∪ I') (stabilizer_of_coloring.mono hI (coordinate_projection_support.depends_on_implies_membership Finset.subset_union_left)),
    flow_on_measurable_element (I := I ∪ I') (stabilizer_of_coloring.mono hI' (coordinate_projection_support.depends_on_implies_membership Finset.subset_union_right))]
  refine ((proj_is_lipschitz_one (fiber_measurable_sieve_projection_bounds (coordinate_projection_probabilistic_independence_bounds (I ∪ I')))).dist_le_mul _ _).trans ?_
  simpa using shift_preserves_distance_orthogonal_shift_algebra u (θ • indexed_module_construction W (I ∪ I')) u' (θ • indexed_module_construction W (I ∪ I'))

theorem flow_preserves_measurability {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {u : W.M.F} (hu : stabilizer_of_coloring Z u) (θ : ℝ≥0) :
    stabilizer_of_coloring Z (predicate_monotone_in_radius_v2 W θ u) := by
  intro g hg
  rw [flow_commutes_with_group_action_probabilistic_independence_bounds_3 g (stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hu one_point_weighted_sum_probabilistic_independence_bounds) θ, hu g hg]

theorem flow_near_additivity_bound [Fintype Γ] {T₁ : saturation_set → Γ} {Z : saturation_set → Δ} (hT : proper_analytic_action_data T₁) (h : Indep T₁ Z)
    {u₁ sum_problem_instance_parameters : W.M.F} (h₁ : stabilizer_of_coloring T₁ u₁) (h₂ : stabilizer_of_coloring Z sum_problem_instance_parameters) (θ : ℝ≥0) (n₁ : is_nonpositive_on_special_set u₁)
    (n₁' : is_nonpositive_on_special_set (predicate_monotone_in_radius_v2 W θ u₁)) : dist (predicate_monotone_in_radius_v2 W θ (u₁ ⊞₂ sum_problem_instance_parameters)) (predicate_monotone_in_radius_v2 W θ u₁ ⊞₂ predicate_monotone_in_radius_v2 W θ sum_problem_instance_parameters) ^ 2 ≤
      2 * (p_adic_norm_formula u₁ + θ * √(H T₁)) * p_adic_norm_formula (proj_onto_set (predicate_monotone_in_radius_v2 W θ sum_problem_instance_parameters)) := by
  obtain ⟨g, I, J, hd, hF, hI, left_kernel_of_one_minus_eps⟩ := euclidean_realization_existence (W := W) hT h
  obtain ⟨v₁, rfl⟩ := MulAction.surjective g u₁
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g sum_problem_instance_parameters
  have t₁ : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) v₁ := by simpa only [inv_smul_smul] using hI _ h₁
  have t₂ : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds J) v₂ := by simpa only [inv_smul_smul] using left_kernel_of_one_minus_eps _ h₂
  have hu' : is_nonpositive_on_special_set v₁ := by simpa only [inv_smul_smul] using is_nonpositive_on_special_set.g n₁ g⁻¹
  have hc' : is_nonpositive_on_special_set (predicate_monotone_in_radius_v2 W θ v₁) := by
    simpa only [← flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ⟨_, t₁⟩ θ, inv_smul_smul] using is_nonpositive_on_special_set.g n₁' g⁻¹
  rw [← smul_add_distributive, ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ⟨_, meas_union_add t₁ t₂⟩ θ, ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ⟨_, t₁⟩ θ, ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ⟨_, t₂⟩ θ,
    ← smul_add_distributive, _root_.dist_smul, (projection_idempotent_invariant _ _).1, group_action_preserves_entropy, flow_on_measurable_element (meas_union_add t₁ t₂),
    flow_on_measurable_element t₁, flow_on_measurable_element t₂]
  rw [flow_on_measurable_element t₁] at hc'
  have hn : p_adic_norm_formula (indexed_module_construction W I) = √(H T₁) := by
    rw [(antipodal_properties (pairing_holds I)).1, ← group_action_preserves_entropy g, ← hF, ← norm_sq_W_eq_H (W := W) hT.1,
      Real.sqrt_sq (show 0 ≤ p_adic_norm_formula (gamma_condition W T₁) from dist_nonneg)]
  have hx : dist (v₁ ⊞₂ θ • indexed_module_construction W I) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I) (v₁ ⊞₂ θ • indexed_module_construction W I)) ≤
      p_adic_norm_formula v₁ + θ * √(H T₁) := by
    refine (proj_minimizes_distance_convex_geometry_busemann (fiber_measurable_sieve_projection_bounds (coordinate_projection_probabilistic_independence_bounds I)) _ t₁).trans ?_
    rw [dist_comm, dist_op_right, norm_smul_nnreal, hn]
    linarith [show 0 ≤ p_adic_norm_formula v₁ from dist_nonneg]
  refine (coordinate_projection_support.rounding_split_error_bound hd (meas_implies t₁) (meas_implies t₂) θ hu' hc').trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx two_pos.le) dist_nonneg

theorem flow_shift_identity [Fintype Γ] {T₁ : saturation_set → Γ} {Z : saturation_set → Δ} (hT : proper_analytic_action_data T₁) (h : Indep T₁ Z)
    {sum_problem_instance_parameters : W.M.F} (h₂ : stabilizer_of_coloring Z sum_problem_instance_parameters) {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) :
    predicate_monotone_in_radius_v2 W θ (ϱ • gamma_condition W T₁ ⊞₂ sum_problem_instance_parameters) = (ϱ - θ) • gamma_condition W T₁ ⊞₂ predicate_monotone_in_radius_v2 W θ sum_problem_instance_parameters := by
  obtain ⟨g, I, J, hd, hF, -, left_kernel_of_one_minus_eps⟩ := euclidean_realization_existence (W := W) hT h
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g sum_problem_instance_parameters
  obtain ⟨d, rfl⟩ : ∃ d, ϱ = d + θ := ⟨ϱ - θ, (tsub_add_cancel_of_le hθ).symm⟩
  have hloc := independent_family_measure.reindex_is_local I
  have hfix : ∀ c : ℝ≥0, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) (c • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) := fun c g hg => by
    rw [scalar_mul_commute_probabilistic_independence_bounds, W_Z_satisfies_predicate hloc g hg]
  have opaque_X_property_from_group_data : ∀ c : ℝ≥0, is_nonpositive_on_special_set (c • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) := is_nonpositive_on_special_set.smul (loc_implies_of_construction hloc)
  have t₂ : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds J) v₂ := by simpa only [inv_smul_smul] using left_kernel_of_one_minus_eps _ h₂
  have t := meas_union_add (hfix (d + θ)) t₂
  have hw : (d + θ) • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) ⊞₂ θ • indexed_module_construction W I = d • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) := by
    have e := (valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility (pairing_holds I)
      (show valid_params_probabilistic_independence_bounds (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) 0 by simp [normed_smul_metric_space.valid_params_probabilistic_independence_bounds]) d θ).2
    simpa only [op_commutativity (0 : W.M.F), op_zero_right] using e
  have hw' : preserves_truncation (coordinate_projection_probabilistic_independence_bounds I) ((d + θ) • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) ⊞₂ θ • indexed_module_construction W I) = d • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) := by
    rw [hw]; exact proj_of_mem_eq_self (fiber_measurable_sieve_projection_bounds (coordinate_projection_probabilistic_independence_bounds I)) (hfix d)
  have key := coordinate_projection_support.rounding_split_error_bound hd (meas_implies (hfix (d + θ))) (meas_implies t₂) θ (opaque_X_property_from_group_data _)
    (by rw [hw']; exact opaque_X_property_from_group_data d)
  rw [hw', hw, dist_self, mul_zero, zero_mul] at key
  have e := eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm key (sq_nonneg _)))
  have e₁ : ∀ c : ℝ≥0, c • gamma_condition W T₁ = g • (c • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) := fun c => by rw [hF, scalar_mul_commute_probabilistic_independence_bounds]
  rw [add_tsub_cancel_right, e₁, e₁, ← smul_add_distributive, ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ⟨_, t⟩ θ, ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ⟨_, t₂⟩ θ, ← smul_add_distributive,
    flow_on_measurable_element t, flow_on_measurable_element t₂, e]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem equiv_map_expansion {y : (saturation_set → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : saturation_set → Γ}
    (h : proper_analytic_action_data (pair_height_add E E')) : meet_ladder W l y E = preserves_truncation E (y E' ⊞₂ l • gamma_condition W fun ω => E ω + E' ω) := by
  have hex : ∃ E', proper_analytic_action_data (pair_height_add E E') := ⟨E', h⟩
  rw [meet_ladder, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, h_k_exists_3, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  obtain ⟨-, h_disjoint_surj_3, hI₀⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hex.choose_spec
  obtain ⟨g, hg, h_witt_in_filter⟩ := renaming_stabilizer_and_projections.equiv_basis_exists h_disjoint_surj_3 h_k_exists_3 (Indep.symm hI₀) (Indep.symm hI)
  have key := equiv_group_action_commute hy l hex.choose_spec g
  obtain ⟨hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ := common_fixed_set_nonempty_closed (X := W.M.F) {g | loc_action g E = E}
  have hfix : stabilizer_of_coloring E (preserves_truncation E (y hex.choose ⊞₂ l • gamma_condition W fun ω => E ω + hex.choose ω)) :=
    (projection_properties_probabilistic_independence_bounds_3 hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation _).1
  rw [hg, h_witt_in_filter] at key
  rw [← key, hfix g h_witt_in_filter]

omit [W.IsDense] in
theorem transformed_map_is_equiv {y : (saturation_set → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (meet_ladder W l y) := by
  intro g E hE
  obtain ⟨E', h_k_exists_3, hI⟩ := integer_module_rank_bound Γ hE.1
  have h : proper_analytic_action_data (pair_height_add E E') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, h_k_exists_3, Indep.symm hI⟩
  have hg : proper_analytic_action_data (pair_height_add (loc_action g E) (loc_action g E')) := proper_analytic_action_data.loc_action h g
  rw [equiv_map_expansion hy l h, equiv_map_expansion hy l hg, equiv_group_action_commute hy l h g]

private theorem convolution_decomposition_with_independent {y : (saturation_set → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {C D E'' : saturation_set → Γ}
    (hC : proper_analytic_action_data C) (hD : proper_analytic_action_data D) (hE : proper_analytic_action_data E'') (h₁ : Indep E'' (pair_height_add D C)) (h₂ : Indep D C) :
    (l • gamma_condition W D) ⊞₂ meet_ladder W l y C =
      preserves_truncation (pair_height_add D C) (y E'' ⊞₂ l • gamma_condition W (pair_height_add D fun ω => C ω + E'' ω)) := by
  have indep_mono_2 : Indep D (pair_height_add C E'') := Indep.mono (Indep.shift_associativity h₁ h₂).2
    (fun _ _ h => h) (fun _ _ h => by simp_all [pair_height_add])
  have hp : proper_analytic_action_data (pair_height_add C E'') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hC, hE, Indep.symm
    (Indep.mono h₁ (fun _ _ h => h) (fun _ _ h => by simp_all [pair_height_add]))⟩
  have hS : measurable_wrt (fun ω => C ω + E'' ω) (pair_height_add C E'') := fun _ _ h => by simp_all [pair_height_add]
  have hxD : is_nonpositive_on_special_set (l • gamma_condition W D) := fun p hp => by
    rw [inner_smul_left_nnreal]; exact mul_nonpos_of_nonneg_of_nonpos l.2 (loc_implies_of_construction hD.1 p hp)
  have nat_degree_eq_d := meas_scalar_mul (W_Z_satisfies_predicate (W := W) hD.1) l
  have h_witness_84 : stabilizer_of_coloring (pair_height_add C E'') (y E'') :=
    stabilizer_of_coloring.mono (fun g hg => by rw [hy g E'' hE, hg]) (fun _ _ h => by simp_all [pair_height_add])
  have in_tsch_eval : stabilizer_of_coloring (pair_height_add C E'') (l • gamma_condition W fun ω => C ω + E'' ω) :=
    stabilizer_of_coloring.mono (meas_scalar_mul (W_Z_satisfies_predicate (Loc.comp hp.1 fun q : Γ × Γ => q.1 + q.2)) l) hS
  rw [equiv_map_expansion hy l hp, ← (projection_commutes_with_addition indep_mono_2 (fun _ _ h => by simp_all [pair_height_add]) hxD
    nat_degree_eq_d fun g hg => by rw [smul_add_distributive, h_witness_84 g hg, in_tsch_eval g hg]), op_commutativity (y E''),
    (dist_add_indep_eq indep_mono_2 hxD nat_degree_eq_d in_tsch_eval h_witness_84).2, op_commutativity,
    ← normed_smul_metric_space.box_equivariant, (indep_pair_map_add_and_orthogonal (Indep.mono indep_mono_2 (fun _ _ h => h) hS)).1]

theorem scaled_q_and_g_bound {y : (saturation_set → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) :
    Le (meet_ladder W l y) fun E => l • gamma_condition W E := by
  intro A D h
  obtain ⟨hA, hD, hAD⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  obtain ⟨E'', hE, hI⟩ := integer_module_rank_bound Γ h.1
  obtain ⟨hB, hBD⟩ : proper_analytic_action_data (fun ω => A ω + D ω) ∧ Indep (fun ω => A ω + D ω) D :=
    Indep.apply_equiv_x hA hAD (fun d => Equiv.addRight d)
  show (meet_ladder W l y fun ω => A ω + D ω) ⊞₂ l • gamma_condition W D = meet_ladder W l y A ⊞₂ l • gamma_condition W D
  rw [op_commutativity _ (l • gamma_condition W D), op_commutativity (meet_ladder W l y A), convolution_decomposition_with_independent hy l hA hD hE
      (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [pair_height_add])) (Indep.symm hAD),
    convolution_decomposition_with_independent hy l hB hD hE (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [pair_height_add]))
      (Indep.symm hBD),
    barycenter_eq_of_equivalent (sigma_algebra_equality fun ω ω' hd => by rw [hd, add_left_inj]).1
      (sigma_algebra_equality fun ω ω' hd => by rw [hd, add_left_inj]).2,
    W_eq_of_mutual_equiv (sigma_algebra_equality fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).1
      (sigma_algebra_equality fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).2]

end entropy_decomposition_determinant.probabilistic_independence_bounds
