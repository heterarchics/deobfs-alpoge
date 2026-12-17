module

public import Proofs.measurable_independence

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_stabilizer_and_projections
open normed_smul_metric_space katet_metric_space

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {𝒦 : Set X}

theorem projection_norm_leq (h : cone_structure_probabilistic_independence_bounds 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, inner_product_form z u ≤ inner_product_form z' u) :
    norm_from_origin (proj 𝒦 z) ≤ norm_from_origin (proj 𝒦 z') := by
  obtain ⟨mem, sq, -⟩ := projection_properties_probabilistic_independence_bounds_2 h hc z
  have h₁ := (projection_properties_probabilistic_independence_bounds_2 h hc z').2.2.1 _ mem
  have h₂ := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 (proj 𝒦 z') (proj 𝒦 z))
  have h₃ := e _ mem
  refine le_of_not_gt fun lt => ?_
  nlinarith [norm_nonneg_normed_cone_structure_2 (proj 𝒦 z')]

theorem proj_eq_of_inner_product_ineq (h : cone_structure_probabilistic_independence_bounds 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦) (e : ∀ v ∈ 𝒦, inner_product_form z v ≤ inner_product_form u v)
    (e' : norm_from_origin u ^ 2 ≤ inner_product_form z u) : proj 𝒦 z = u := by
  have short := projection_norm_leq h hc e
  rw [proj_of_mem_eq_self (h.cone_is_star_convex hc) hu] at short
  have of_target := (projection_properties_probabilistic_independence_bounds_2 h hc z).2.2.2.2 u hu
  have sq := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) short 2
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

theorem proj_norm_decomposition (h : cone_structure_probabilistic_independence_bounds 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm_from_origin z ^ 2 = norm_from_origin (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_sq_formula_geodesic_square_embedding, (projection_properties_probabilistic_independence_bounds_2 h hc z).2.1]
  ring
end Cone

section Hull
variable {X : Type} [MulAction equiv_relabeling_as_monodromy_matrix X] [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X]
  [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X] {Δ : Type}

def renaming_subgroup_2 (Z : product_finite_type → Δ) (J : Finset pair_index_type_entropy_decomposition_determinant) : Subgroup equiv_relabeling_as_monodromy_matrix :=
  stab_u (Setoid.ker Z) ⊓ (renaming_subgroup J).subgroupOf (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)

theorem mem_renaming_stabilizer_iff {Z : product_finite_type → Δ} {J : Finset pair_index_type_entropy_decomposition_determinant} {g : equiv_relabeling_as_monodromy_matrix} : g ∈ renaming_subgroup_2 Z J ↔ loc_rename g Z = Z ∧ Renaming g.1 J :=
  and_congr rename_fixes_iff_kernel.symm Iff.rfl

theorem renaming_subgroup_finite (Z : product_finite_type → Δ) (J : Finset pair_index_type_entropy_decomposition_determinant) : Finite (renaming_subgroup_2 Z J) :=
  haveI := renaming_subgroup_finite_entropy_decomposition_determinant J
  Finite.of_injective (fun g : renaming_subgroup_2 Z J => (⟨g.1.1, g.2.2⟩ : renaming_subgroup J)) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun s : renaming_subgroup J => s.1) e))

theorem depends_on_membership_transfer {I I₀ : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I₀) {Z : product_finite_type → Δ} (morphism_evaluation_at_points : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant))
    {y : X} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y) {A : Set X} (hA : closed_convex_nonempty A)
    (h : ∀ (g : equiv_relabeling_as_monodromy_matrix) (J : Finset pair_index_type_entropy_decomposition_determinant), loc_rename g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    proj_onto_config_range Z y ∈ A := by
  let F : Finset pair_index_type_entropy_decomposition_determinant → Set X := fun J => {v | ∀ g ∈ renaming_subgroup_2 Z (J \ I₀), g • v = v}
  have cc : ∀ J, closed_convex_nonempty (F J) := fun J => (fixed_point_set_nonempty_closed _).1.cone_is_star_convex (fixed_point_set_nonempty_closed _).2
  have anti : Antitone F := fun J J' left_kernel_of_one_minus_eps v boolean_component_weight g hg =>
    boolean_component_weight g (mem_renaming_stabilizer_iff.2 ((mem_renaming_stabilizer_iff.1 hg).imp_right fun r => r.mono (Finset.sdiff_subset_sdiff left_kernel_of_one_minus_eps le_rfl)))
  have inter : ⋂ J, F J = {v : X | ∀ (g : equiv_relabeling_as_monodromy_matrix) (J : Finset pair_index_type_entropy_decomposition_determinant), loc_rename g Z = Z → Renaming g.1 J →
      Disjoint J I₀ → g • v = v} := by
    refine Set.ext fun v => ⟨fun boolean_component_weight g J hg r left_kernel_of_one_minus_eps => Set.mem_iInter.1 boolean_component_weight J g (mem_renaming_stabilizer_iff.2 ⟨hg, ?_⟩),
      fun boolean_component_weight => Set.mem_iInter.2 fun J g hg =>
        boolean_component_weight g _ (mem_renaming_stabilizer_iff.1 hg).1 (mem_renaming_stabilizer_iff.1 hg).2 Finset.sdiff_disjoint⟩
    rwa [Finset.sdiff_eq_self_of_disjoint left_kernel_of_one_minus_eps]
  have lim := proj_tendsto_intersection cc anti ⟨0, Set.mem_iInter.2 fun J g _ => smul_zero_eq_zero_indexed_family_kernel_2 g⟩ y
  rw [inter, proj_fixed_points_eq_cond_exp hd morphism_evaluation_at_points hy] at lim
  refine hA.closed.mem_of_tendsto lim (.of_forall fun J => ?_)
  have := renaming_subgroup_finite Z (J \ I₀)
  let _ := Fintype.ofFinite (renaming_subgroup_2 Z (J \ I₀))
  have : IsIsometricSMul (renaming_subgroup_2 Z (J \ I₀)) X := ⟨fun g => isometry_smul X g.1⟩
  have fixed : F J = MulAction.fixedPoints (renaming_subgroup_2 Z (J \ I₀)) X :=
    Set.ext fun v => ⟨fun boolean_component_weight g => boolean_component_weight g.1 g.2, fun boolean_component_weight g hg => boolean_component_weight ⟨g, hg⟩⟩
  rw [fixed, ← averaging_projection_fixed_points]
  refine weighted_barycenter_in_convex_set _ _ _ (fun _ _ => by positivity) (by simp) hA fun g _ => ?_
  exact h g.1 _ (mem_renaming_stabilizer_iff.1 g.2).1 (mem_renaming_stabilizer_iff.1 g.2).2 Finset.sdiff_disjoint
end Hull

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Γ Δ : Type} {I I' : Finset pair_index_type_entropy_decomposition_determinant}

theorem dist_preserved_under_shift {x y y' : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x) (hy : all_steps_in_complement_family W I y)
    (hy' : all_steps_in_complement_family W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  have one : ∀ v : W.M.F, (partition_block.identity_basis I).g⁻¹ • v = v := fun v => by rw [partition_block.identity_basis, inv_one, one_smul]
  exact (isometry_and_assoc_shift (B := partition_block.identity_basis I) hN ((one x).symm ▸ hx :) ((one y).symm ▸ hy :) ((one y').symm ▸ hy' :)).1

theorem inner_product_minimizer_set_nonempty {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x) (hy : all_steps_in_complement_family W I y) (u : W.M.F) :
    closed_convex_nonempty {w | all_steps_in_complement_family W I w ∧ inner_product_form (x ⊞₂ y) u ≤ inner_product_form (x ⊞₂ w) u} := by
  obtain ⟨cone, closed⟩ := finset_condition_nonempty_and_closed (W := W) I
  have cont : Continuous fun w : W.M.F => inner_product_form (x ⊞₂ w) u :=
    inner_continuous_normed_cone_structure_2.comp ((infop_continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  refine ⟨closed.inter (isClosed_le continuous_const cont), ?_, y, hy, le_rfl⟩
  intro w hw w' hw' t ht
  have mem := (cone.cone_is_star_convex closed).convex w hw.1 w' hw'.1 t ht
  have is_isometric_embedding_convex_comb : x ⊞₂ is_isometric_embedding_convex_comb w w' t = is_isometric_embedding_convex_comb (x ⊞₂ w) (x ⊞₂ w') t := by
    refine geodesic_uniqueness ht ?_ ?_
    · rw [dist_preserved_under_shift hN hx hw.1 mem, dist_preserved_under_shift hN hx hw.1 hw'.1, geodesic_dist_from_start w w' ht]
    · rw [dist_preserved_under_shift hN hx mem hw'.1, dist_preserved_under_shift hN hx hw.1 hw'.1, geodesic_dist_to_end w w' ht]
  have extended_config_implies_main := bregman_is_convex_function u (x ⊞₂ w) (x ⊞₂ w') t ht
  refine ⟨mem, ?_⟩
  rw [is_isometric_embedding_convex_comb, dist_symm_normed_cone_structure _ u, dist_symm_normed_cone_structure _ u]
  have h₁ := hw.2
  have h₂ := hw'.2
  rw [dist_symm_normed_cone_structure _ u, dist_symm_normed_cone_structure _ u] at h₁ h₂
  nlinarith [ht.1, ht.2]

theorem inner_product_ineq_disjoint_supports (hd : Disjoint I I') {Z' : product_finite_type → Δ} (hZ' : DependsOn Z' (I' : Set pair_index_type_entropy_decomposition_determinant)) {x y u : W.M.F}
    (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x) (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I' y)
    (hu : ∀ (g : equiv_relabeling_as_monodromy_matrix) (J : Finset pair_index_type_entropy_decomposition_determinant), loc_rename g Z' = Z' → Renaming g.1 J → Disjoint J I → g • u = u) :
    inner_product_form (x ⊞₂ y) u ≤ inner_product_form (x ⊞₂ proj_onto_config_range Z' y) u := by
  refine (depends_on_membership_transfer hd.symm hZ' hy (inner_product_minimizer_set_nonempty hN hx (hy.sqrt_2 hd) u) fun g J hg r left_kernel_of_one_minus_eps => ?_).2
  refine ⟨(hy.sqrt_2 hd).g r left_kernel_of_one_minus_eps.symm, le_of_eq ?_⟩
  rw [← smul_invariant_pairing g, smul_add_2, hx g J r left_kernel_of_one_minus_eps.symm, hu g J hg r left_kernel_of_one_minus_eps]

theorem projection_decomposition_disjoint (hd : Disjoint I I') {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x) (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I' y) :
    proj_onto_indexed_set_probabilistic_independence_bounds_2 I (x ⊞₂ y) = x ⊞₂ proj_onto_special_set y := by
  obtain ⟨cone, closed⟩ := indexed_set_nonempty_closed (X := W.M.F) I
  obtain ⟨inv, sq, -⟩ := projection_properties_probabilistic_independence_bounds_2 special_set_nonempty_closed_probabilistic_independence_bounds_2.1 special_set_nonempty_closed_probabilistic_independence_bounds_2.2 y
  have greedy_orthogonal_outside : inner_product_form x (proj_onto_special_set y) = 0 := hN.inner_prod_null_atom ⟨I, hx⟩ inv
  refine proj_eq_of_inner_product_ineq cone closed (cone.box _ hx _ fun g _ _ _ => inv g) (fun v boolean_component_weight => ?_) ?_
  · rw [← barycenter_of_constant_weight ()]
    exact inner_product_ineq_disjoint_supports hd (fun _ _ _ => rfl) hN hx hy fun g J _ r left_kernel_of_one_minus_eps => boolean_component_weight g J r left_kernel_of_one_minus_eps.symm
  · have h₁ := inner_add_le_right (x ⊞₂ y) x (proj_onto_special_set y)
    have h₂ := inner_add_le_right x x y
    have h₃ := inner_add_le_right (proj_onto_special_set y) x y
    rw [inner_self_eq_norm_sq_normed_cone_structure_2, inner_prod_disjoint_supports hd hN hx hy, dist_symm_normed_cone_structure] at h₂
    rw [dist_symm_normed_cone_structure _ x, greedy_orthogonal_outside, dist_symm_normed_cone_structure _ y, dist_symm_normed_cone_structure (proj_onto_special_set y)] at h₃
    rw [norm_add_sq_x, greedy_orthogonal_outside]
    change inner_product_form y (proj_onto_special_set y) = norm_from_origin (proj_onto_special_set y) ^ 2 at sq
    linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_stabilizer_and_projections
