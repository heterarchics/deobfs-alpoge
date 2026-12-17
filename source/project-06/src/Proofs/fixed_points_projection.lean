module

public import Proofs.empty_module_placeholder_2
public import Proofs.renaming_subgroup
import Proofs.restricted_renaming_subgroup

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space restricted_renaming_subgroup
set_option warn.classDefReducibility false
universe u

variable {X : Type} [MetricSpace X] [katet_metric_space X] [MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X] [IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X]

abbrev fixed_points_set_entropy_decomposition_determinant_2 (X : Type) [MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X] (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) : Set X := MulAction.fixedPoints (stab_u Z) X

omit [MetricSpace X] [katet_metric_space X] [IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X] in
private theorem mem_fixed_points_iff_entropy_decomposition_determinant {H : Subgroup (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)} {p : X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p := ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

omit [MetricSpace X] [katet_metric_space X] [IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X] in
private theorem fixed_points_antitone {H H' : Subgroup (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => mem_fixed_points_iff_entropy_decomposition_determinant.2 fun g hg => mem_fixed_points_iff_entropy_decomposition_determinant.1 hp g (h hg)

private theorem config_range_convex (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) (H : Subgroup (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)) :
    closed_convex_nonempty (MulAction.fixedPoints H X) :=
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X g.1⟩
  fixed_set_is_closed (h.imp fun _ hp g => hp g.1)

private theorem proj_equivariant_under_group {K K' : Set X} (hK : closed_convex_nonempty K) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  have image : (g • ·) '' K = K' := by
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ (e z).2 hz, fun hy => ⟨g⁻¹ • y, (e _).1 (by simpa using hy), by simp⟩⟩
  rw [← image]
  exact (isometry_commutes_proj (isometry_smul X g) hK p).symm

private theorem central_element_fixes_projection (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) {H : Subgroup (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)}
    {s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  rw [← proj_equivariant_under_group (K' := MulAction.fixedPoints H X) (config_range_convex h H) s, hp]
  intro y
  refine mem_fixed_points_iff_entropy_decomposition_determinant.trans (.trans (forall₂_congr fun g hg => ?_) mem_fixed_points_iff_entropy_decomposition_determinant.symm)
  rw [← mul_smul, ← comm g hg, mul_smul, smul_left_cancel_iff]

omit [katet_metric_space X] in
private theorem dist_bound_conjugation {g s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have of_target : dist (s • q) q ≤ 2 * dist q'' q := by
    have triangular_map := dist_triangle (s • q) (s • q'') q
    rw [_root_.dist_smul, dist_comm q q'', hs] at triangular_map
    linarith
  have first : dist (s • g • q) q = dist (s • q) q :=
    calc dist (s • g • q) q = dist ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) := by
          rw [hq]; simp [mul_smul]
      _ = dist (s • q) q := _root_.dist_smul _ _ _
  have triangular_map := dist_triangle (s • g • q) q (s • q)
  rw [_root_.dist_smul, first, dist_comm q] at triangular_map
  linarith

private theorem proj_intersection_fixed_points (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) {I I' : Finset pair_index_type_entropy_decomposition_determinant} {p : X}
    (hp : p ∈ fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux I')) :
    proj (⋂ S, MulAction.fixedPoints (finset_membership_weight I I' S) X) p ∈ fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (finset_membership_weight I I' S) X).Nonempty :=
    h.imp fun _ hy => Set.mem_iInter.2 fun _ g => hy g.1
  have cc := fun S => config_range_convex h (finset_membership_weight I I' S)
  have lim := proj_tendsto_intersection cc (fun _ _ le => fixed_points_antitone (restricted_renaming_monotone le)) ne p
  have mem := Set.mem_iInter.1 (proj_mem (closed_convex_nonempty.convex_iInter_x cc ne) p)
  refine mem_fixed_points_iff_entropy_decomposition_determinant.2 fun g hg => dist_le_zero.1 ?_
  have zero := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul 4
  rw [mul_zero] at zero
  refine ge_of_tendsto' zero fun S => ?_
  obtain ⟨s, step_bound_transfer, comm, S', conj⟩ := centralizer_element_exists_in_restricted_renaming S hg
  exact dist_bound_conjugation (mem_fixed_points_iff_entropy_decomposition_determinant.1 (mem S') _ conj) (central_element_fixes_projection h comm (mem_fixed_points_iff_entropy_decomposition_determinant.1 hp s step_bound_transfer))

theorem proj_coincides_on_larger_fixed_points (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty)
    (I I' : Finset pair_index_type_entropy_decomposition_determinant) (p : X) (hp : p ∈ MulAction.fixedPoints (stab_u (submodule_family_from_aux I')) X) :
    proj (MulAction.fixedPoints (stab_u (submodule_family_from_aux I)) X) p =
      proj (MulAction.fixedPoints (stab_u (submodule_family_from_aux (I ∩ I'))) X) p := by
  have small : fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux (I ∩ I')) ⊆ fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux I) :=
    fixed_points_antitone (subgroup_monotone_in_support (support_antitone_subset Finset.inter_subset_left))
  have cubic_growth_dominance : fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux I) ⊆ ⋂ S, MulAction.fixedPoints (finset_membership_weight I I' S) X :=
    Set.subset_iInter fun S => fixed_points_antitone (restricted_renaming_le_support_subgroup S)
  have cc := closed_convex_nonempty.convex_iInter_x (fun S => config_range_convex h (finset_membership_weight I I' S)) ((config_range_convex h _).ne.mono cubic_growth_dominance)
  have mem := proj_intersection_fixed_points (I := I) h hp
  rw [proj_subset_compat (config_range_convex h _) cc cubic_growth_dominance (small mem),
    proj_subset_compat (config_range_convex h _) cc (small.trans cubic_growth_dominance) mem]
theorem fixed_points_set_is_convex_entropy_decomposition_determinant (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) : closed_convex_nonempty (fixed_points_set_entropy_decomposition_determinant_2 X Z) :=
  config_range_convex h _
omit [MetricSpace X] [katet_metric_space X] [IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X] in
theorem fixed_set_antitone {Z Z' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (h : Z ≤ Z') : fixed_points_set_entropy_decomposition_determinant_2 X Z' ⊆ fixed_points_set_entropy_decomposition_determinant_2 X Z := fixed_points_antitone (subgroup_monotone_in_support h)
omit [MetricSpace X] [katet_metric_space X] [IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X] in
theorem fixed_set_empty_subgroup : fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux ∅) = MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X :=
  Set.ext fun _ => ⟨fun H g => H ⟨g, fun _ => funext fun n => absurd n.2 (Finset.notMem_empty _)⟩, fun H g => H g.1⟩
theorem fixed_set_intersection (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) (I I' : Finset pair_index_type_entropy_decomposition_determinant) :
    fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux I) ∩ fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux I') = fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_inter
    (fixed_set_antitone (support_antitone_subset Finset.inter_subset_left)) (fixed_set_antitone (support_antitone_subset Finset.inter_subset_right)))
  rw [← proj_of_mem_eq_self (fixed_points_set_is_convex_entropy_decomposition_determinant h _) hp.1, proj_coincides_on_larger_fixed_points h I I' p hp.2]
  exact proj_mem (fixed_points_set_is_convex_entropy_decomposition_determinant h _) p
theorem projection_distance_inequality (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) (I I' : Finset pair_index_type_entropy_decomposition_determinant) (p : X) :
    dist p (proj (fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux I)) p) ^ 2 + dist p (proj (fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux I')) p) ^ 2 :=
  proj_intersection_subadditivity (K := fun I => fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux I))
    ⟨fun _ => fixed_points_set_is_convex_entropy_decomposition_determinant h _, fixed_set_intersection h,
      fun S T y hy => (proj_coincides_on_larger_fixed_points h S T y hy).symm ▸ proj_mem (fixed_points_set_is_convex_entropy_decomposition_determinant h _) y⟩ p I I'
theorem projection_displacement_bound (h : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty) (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) (p : X) (r : ℝ)
    (hr : ∀ g ∈ stab_u Z, dist (g • p) p ≤ r) : dist p (proj (fixed_points_set_entropy_decomposition_determinant_2 X Z) p) ≤ r := by
  have : IsIsometricSMul (stab_u Z) X := ⟨fun g => isometry_smul X g.1⟩
  obtain ⟨y, hy, hd⟩ := fixed_point_near_orbit_convex_geometry_busemann (G := stab_u Z) p r fun g => hr g.1 g.2
  exact (proj_le_any_point_in_set (fixed_points_set_is_convex_entropy_decomposition_determinant h Z) p hy).trans (dist_comm y p ▸ hd)

end entropy_decomposition_determinant
