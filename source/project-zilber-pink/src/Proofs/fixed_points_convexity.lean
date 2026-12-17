module
public import Proofs.empty_module_placeholder_3
public import Proofs.renaming_subgroup
import Proofs.renaming_subgroup_props

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space restricted_renaming_subgroup
set_option warn.classDefReducibility false
universe u

variable {X : Type} [MetricSpace X] [katet_metric_space X] [MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X] [IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X]

abbrev fixed_field_membership (X : Type) [MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X] (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) : Set X := MulAction.fixedPoints (lift_matrix_invariance Z) X
omit [MetricSpace X] [katet_metric_space X] [IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X] in
private theorem fixed_points_iff_every_element_fixes {H : Subgroup (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)} {p : X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p :=
  ⟨fun hp g hg => hp ⟨g, hg⟩, fun hp g => hp g g.2⟩
omit [MetricSpace X] [katet_metric_space X] [IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X] in
private theorem fixed_points_anti_mono {H H' : Subgroup (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => fixed_points_iff_every_element_fixes.2 fun g hg => fixed_points_iff_every_element_fixes.1 hp g (h hg)
private theorem fiber_measurable_sieve_projection_bounds (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) (H : Subgroup (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)) :
    closed_convex_nonempty (MulAction.fixedPoints H X) := by
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)⟩
  exact fixedPoints_is_compact (let ⟨x, hx⟩ := h; ⟨x, fixed_points_iff_every_element_fixes.2 fun g _ => hx g⟩)
private theorem proj_equivariant_under_set_map {K K' : Set X} (hK : closed_convex_nonempty K) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  rw [isometry_commutes_with_projection_convex_geometry_busemann (isometry_smul X g) hK p]
  congr 1
  ext y
  rw [Set.image_smul, Set.mem_smul_set_iff_inv_smul_mem, ← e, smul_inv_smul]
private theorem centralizer_element_fixes_projection (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) {H : Subgroup (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)}
    {s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  have e : ∀ y, s • y ∈ MulAction.fixedPoints H X ↔ y ∈ MulAction.fixedPoints H X := fun y => by
    simp only [fixed_points_iff_every_element_fixes]
    exact ⟨fun hy g hg => smul_left_cancel s (by rw [← mul_smul, comm g hg, mul_smul, hy g hg]),
      fun hy g hg => by rw [← mul_smul, ← comm g hg, mul_smul, hy g hg]⟩
  rw [← proj_equivariant_under_set_map (fiber_measurable_sieve_projection_bounds h H) s e p, hp]
omit [katet_metric_space X] in
private theorem dist_conjugated_action_bound {g s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have h1 := dist_triangle (s • q) (s • q'') q
  have h2 := dist_triangle ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) (s • q)
  rw [_root_.dist_smul, hs, dist_comm q] at h1
  rw [_root_.dist_smul, hq, ← mul_smul, inv_mul_cancel_right, mul_smul, _root_.dist_smul, dist_comm q] at h2
  linarith
private theorem proj_intersection_in (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) {I I' : Finset pair_index_type_entropy_decomposition_determinant} {p : X}
    (hp : p ∈ fixed_field_membership X (submodule_family_from_aux I')) :
    proj (⋂ S, MulAction.fixedPoints (valuation_comap_le I I' S) X) p ∈ fixed_field_membership X (submodule_family_from_aux (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (valuation_comap_le I I' S) X).Nonempty :=
    let ⟨x, hx⟩ := h; ⟨x, Set.mem_iInter.2 fun S => fixed_points_iff_every_element_fixes.2 fun g _ => hx g⟩
  have hq := proj_mem (closed_convex_nonempty.convex_set_iInter (fun S => fiber_measurable_sieve_projection_bounds h _) ne) p
  have lim := (tendsto_iff_dist_tendsto_zero.1
    (proj_antitone_tendsto (fun S => fiber_measurable_sieve_projection_bounds h _) (fun _ _ hST => fixed_points_anti_mono (monotone_restricted_renaming_subgroup_3 hST)) ne p)).const_mul (4 : ℝ)
  rw [mul_zero] at lim
  refine fixed_points_iff_every_element_fixes.2 fun g hg => dist_le_zero.1 (ge_of_tendsto' lim fun S => ?_)
  obtain ⟨s, hs, comm, S', hS'⟩ := existence_of_commuting_conjugator S hg
  exact dist_conjugated_action_bound (fixed_points_iff_every_element_fixes.1 (Set.mem_iInter.1 hq S') _ hS')
    (centralizer_element_fixes_projection h comm (fixed_points_iff_every_element_fixes.1 hp s hs))
theorem proj_intersection_eq (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty)
    (I I' : Finset pair_index_type_entropy_decomposition_determinant) (p : X) (hp : p ∈ MulAction.fixedPoints (lift_matrix_invariance (submodule_family_from_aux I')) X) :
    proj (MulAction.fixedPoints (lift_matrix_invariance (submodule_family_from_aux I)) X) p =
      proj (MulAction.fixedPoints (lift_matrix_invariance (submodule_family_from_aux (I ∩ I'))) X) p := by
  have opaque_X_property_from_group_data := proj_intersection_in (I := I) h hp
  have h_fixed_pts_subset : fixed_field_membership X (submodule_family_from_aux (I ∩ I')) ⊆ ⋂ S, MulAction.fixedPoints (valuation_comap_le I I' S) X :=
    Set.subset_iInter fun S => fixed_points_anti_mono inf_le_left
  have hK := closed_convex_nonempty.convex_set_iInter (fun S => fiber_measurable_sieve_projection_bounds h _) ⟨_, h_fixed_pts_subset opaque_X_property_from_group_data⟩
  exact (proj_subset_compat (fiber_measurable_sieve_projection_bounds h _) hK (Set.subset_iInter fun S => fixed_points_anti_mono (bounded_by_restricted_renaming_subgroup S))
    (fixed_points_anti_mono (monotone_restricted_renaming_subgroup_2 (subset_reverses_order Finset.inter_subset_left)) opaque_X_property_from_group_data)).trans
    (proj_subset_compat (fiber_measurable_sieve_projection_bounds h _) hK h_fixed_pts_subset opaque_X_property_from_group_data).symm
theorem is_convex (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) : closed_convex_nonempty (fixed_field_membership X Z) :=
  fiber_measurable_sieve_projection_bounds h (lift_matrix_invariance Z)
omit [MetricSpace X] [katet_metric_space X] [IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X] in
theorem fixed_set_antitone {Z Z' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (h : Z ≤ Z') : fixed_field_membership X Z' ⊆ fixed_field_membership X Z := fixed_points_anti_mono (monotone_restricted_renaming_subgroup_2 h)
omit [MetricSpace X] [katet_metric_space X] [IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X] in
theorem empty_finset_eq_fixed_points : fixed_field_membership X (submodule_family_from_aux ∅) = MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X :=
  Set.ext fun _ => ⟨fun hp g => hp ⟨g, fun _ => funext fun n => (Finset.notMem_empty _ n.2).elim⟩,
    fun hp => fixed_points_iff_every_element_fixes.2 fun g _ => hp g⟩
theorem intersection_eq (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) (I I' : Finset pair_index_type_entropy_decomposition_determinant) :
    fixed_field_membership X (submodule_family_from_aux I) ∩ fixed_field_membership X (submodule_family_from_aux I') = fixed_field_membership X (submodule_family_from_aux (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p ⟨h1, h2⟩ => ?_) (Set.subset_inter
    (fixed_set_antitone (subset_reverses_order Finset.inter_subset_left)) (fixed_set_antitone (subset_reverses_order Finset.inter_subset_right)))
  rw [← proj_of_mem_eq_self (is_convex h (submodule_family_from_aux I)) h1, proj_intersection_eq h I I' p h2]
  exact proj_mem (is_convex h _) p
theorem proj_intersection_pythagorean_bound (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) (I I' : Finset pair_index_type_entropy_decomposition_determinant) (p : X) :
    dist p (proj (fixed_field_membership X (submodule_family_from_aux (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (fixed_field_membership X (submodule_family_from_aux I)) p) ^ 2 + dist p (proj (fixed_field_membership X (submodule_family_from_aux I')) p) ^ 2 := by
  have hb := proj_mem (is_convex h (submodule_family_from_aux (I ∩ I'))) (proj (fixed_field_membership X (submodule_family_from_aux I')) p)
  rw [← proj_intersection_eq h I I' _ (proj_mem (is_convex h _) p)] at hb
  exact (pow_le_pow_left₀ dist_nonneg (proj_minimizes_distance_convex_geometry_busemann (is_convex h _) p hb) 2).trans
    (projection_triangle_inequality_convex_geometry_busemann (is_convex h (submodule_family_from_aux I)) p _)
theorem proj_displacement_bound (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) (p : X) (r : ℝ)
    (hr : ∀ g ∈ lift_matrix_invariance Z, dist (g • p) p ≤ r) : dist p (proj (fixed_field_membership X Z) p) ≤ r := by
  have : IsIsometricSMul (lift_matrix_invariance Z) X := ⟨fun g => isometry_smul X (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)⟩
  obtain ⟨q, hq, hd⟩ := exists_fixed_point_near_orbit (G := lift_matrix_invariance Z) p r fun g => hr g g.2
  exact (proj_minimizes_distance_convex_geometry_busemann (is_convex h Z) p hq).trans ((dist_comm p q).trans_le hd)

end entropy_decomposition_determinant
