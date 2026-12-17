module
public import Proofs.approximation_orthogonality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {g : equiv_relabeling_as_monodromy_matrix}

private theorem nonempty_cuspidal_set : closed_convex_nonempty {y : W.M.F | stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) y} :=
  convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (coordinate_projection_probabilistic_independence_bounds I₀)).1 (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (coordinate_projection_probabilistic_independence_bounds I₀)).2

private theorem invariant_action_sum_zero (hg : loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) (θ : ℝ≥0) :
    θ • (g • indexed_module_construction W I₀) ⊞₂ θ • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀) = 0 := by
  have h : gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀) ⊞₂ g • indexed_module_construction W I₀ = 0 := orthogonality_under_reindexing hg
  rw [← box_equivariant, op_commutativity, h, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]

private theorem invariant_action_orthogonality (hg : loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) {u : W.M.F} (hu : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) u) (θ : ℝ≥0) :
    valid_params_probabilistic_independence_bounds (θ • (g • indexed_module_construction W I₀)) (θ • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) u := by
  have h : fin_sum_inclusion u (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) + fin_sum_inclusion u (g • indexed_module_construction W I₀) = 0 := opposite_elements_under_reindexing hg hu
  show fin_sum_inclusion u (θ • (g • indexed_module_construction W I₀)) + fin_sum_inclusion u (θ • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) = 0
  rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure]
  calc (θ : ℝ) * fin_sum_inclusion u (g • indexed_module_construction W I₀) + θ * fin_sum_inclusion u (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀))
      = θ * (fin_sum_inclusion u (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) + fin_sum_inclusion u (g • indexed_module_construction W I₀)) := by ring
    _ = 0 := by rw [h, mul_zero]

theorem approximation_within_eta.perturbation {η r : ℝ} {u u' : W.M.F} (hu : approximation_within_eta I₀ η u) (h : dist u u' ≤ r) : approximation_within_eta I₀ (η + r) u' := by
  unfold approximation_within_eta at hu ⊢
  calc dist u' (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u') ≤ dist u' (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) := proj_minimizes_distance_convex_geometry_busemann nonempty_cuspidal_set u' (proj_mem nonempty_cuspidal_set u)
    _ ≤ dist u' u + dist u (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) := dist_triangle _ _ _
    _ ≤ η + r := by rw [dist_comm] at h; linarith

theorem approximation_within_eta.dist_conjugated_action_bound {η : ℝ} {u : W.M.F} (hu : approximation_within_eta I₀ η u) (hg : loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) :
    dist (g • u) u ≤ 2 * η := by
  have hp : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) := proj_mem nonempty_cuspidal_set u
  have hgp : g • preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u = preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u := hp g hg
  unfold approximation_within_eta at hu
  calc dist (g • u) u ≤ dist (g • u) (g • preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) + dist (g • preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) u := dist_triangle _ _ _
    _ = dist u (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) + dist (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) u := by rw [_root_.dist_smul, hgp]
    _ ≤ 2 * η := by rw [dist_comm (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) u]; linarith

theorem translation_preserves_distance_additive_combinatorics_sieve (hg : loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) {u u' : W.M.F} (hu : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) u)
    (hu' : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) u') (θ : ℝ≥0) :
    dist (u ⊞₂ θ • (g • indexed_module_construction W I₀)) (u' ⊞₂ θ • (g • indexed_module_construction W I₀)) = dist u u' := by
  exact valid_params_probabilistic_independence_bounds.shift_preserves_distance_orthogonal_shift_algebra (invariant_action_sum_zero hg θ) (invariant_action_orthogonality hg hu θ) (invariant_action_orthogonality hg hu' θ)

theorem midpoint_commutes_with_translation (hg : loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) {u u' : W.M.F} (hu : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) u)
    (hu' : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) u') (θ : ℝ≥0) :
    mid u u' ⊞₂ θ • (g • indexed_module_construction W I₀) = mid (u ⊞₂ θ • (g • indexed_module_construction W I₀)) (u' ⊞₂ θ • (g • indexed_module_construction W I₀)) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) (to_transfer_data u u' (1 / 2)) := nonempty_cuspidal_set.convex u hu u' hu' _ ht
  unfold katet_metric_space.mid
  apply geodesic_uniqueness ht
  · rw [translation_preserves_distance_additive_combinatorics_sieve hg hu hm, translation_preserves_distance_additive_combinatorics_sieve hg hu hu', geodesic_distance_property u u' ht]
  · rw [translation_preserves_distance_additive_combinatorics_sieve hg hm hu', translation_preserves_distance_additive_combinatorics_sieve hg hu hu', geodesic_dist_to_endpoint u u' ht]

theorem translation_distance_inequality (hg : loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) {η : ℝ} {z y : W.M.F} (hz : approximation_within_eta I₀ η z)
    (θ : ℝ≥0) :
    fin_sum_inclusion (z ⊞₂ θ • (g • indexed_module_construction W I₀)) y ≤ fin_sum_inclusion z y - θ * fin_sum_inclusion (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) y + 2 * η * p_adic_norm_formula y := by
  have norm_nonneg_z : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) z) := proj_mem nonempty_cuspidal_set z
  have z_decomposition : dist z (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) z) ≤ η := hz
  have h1 := inner_lipschitz_in_second_arg y (z ⊞₂ θ • (g • indexed_module_construction W I₀)) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) z ⊞₂ θ • (g • indexed_module_construction W I₀))
  have h2 : dist (z ⊞₂ θ • (g • indexed_module_construction W I₀)) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) z ⊞₂ θ • (g • indexed_module_construction W I₀)) ≤ η := by
    have := shift_preserves_distance_orthogonal_shift_algebra z (θ • (g • indexed_module_construction W I₀)) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) z) (θ • (g • indexed_module_construction W I₀))
    rw [dist_self, add_zero] at this
    linarith
  have h3 := additive_pairing y (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) z ⊞₂ θ • (g • indexed_module_construction W I₀)) (θ • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀))
  rw [valid_params_probabilistic_independence_bounds.of_stab (invariant_action_sum_zero hg θ) (invariant_action_orthogonality hg norm_nonneg_z θ), inner_smul_right_normed_cone_structure] at h3
  have h4 := inner_lipschitz_in_second_arg y (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) z) z
  rw [dist_comm] at h4
  have hy0 := norm_nonneg_normed_cone_structure_3 y
  have h5 := mul_le_mul_of_nonneg_left h2 hy0
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left z_decomposition hy0
  rw [hermitian_trace_form_symmetric (z ⊞₂ θ • (g • indexed_module_construction W I₀)) y, hermitian_trace_form_symmetric z y, hermitian_trace_form_symmetric (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) y]
  linarith

theorem decomposition_of_group_action {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    ∃ (B : partition_block) (u : W.M.F), B.kernel_refines_block_move Z ∧ exists_coloring_stabilizer_probabilistic_independence_bounds_3 u ∧ g • indexed_module_construction W I₀ = u ⊞₂ B.neg_2 W := by
  obtain ⟨I, hI⟩ := one_point_weighted_sum_probabilistic_independence_bounds.loc_action g⁻¹
  have hd : Disjoint I₀ (I \ I₀) := Finset.disjoint_sdiff
  have hU : I₀ ∪ (I \ I₀) = I₀ ∪ I := Finset.union_sdiff_self_eq_union
  have hF : measurable_wrt (loc_action g⁻¹ Z) (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ (I \ I₀))) := fun ω ω' h =>
    hI (fun i hi => congrFun h ⟨i, by rw [hU]; exact Finset.mem_union_right _ hi⟩)
  have hIs : (partition_block.image_finset_under_embedding_dense_module_evaluation (I₀ ∪ (I \ I₀))).Is (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ (I \ I₀))) := independent_family_measure.is_iff_ker_eq_independent_family_measure_3.2 rfl
  have hB : (partition_block.image_finset_under_embedding_dense_module_evaluation (I₀ ∪ (I \ I₀))).kernel_refines_block_move (loc_action g⁻¹ Z) := by
    show (partition_block.image_finset_under_embedding_dense_module_evaluation (I₀ ∪ (I \ I₀))).projection_2 ≤ Setoid.ker (loc_action g⁻¹ Z)
    rw [← hIs]
    intro a b hab
    exact hF a b hab
  have hB' := independent_family_measure.preserved_under_move_independent_family_measure_2 hB g
  rw [independent_family_measure.rename_involutive] at hB'
  obtain ⟨I', hI'⟩ := (independent_family_measure.reindex_is_local (I \ I₀)).loc_action g
  refine ⟨(partition_block.image_finset_under_embedding_dense_module_evaluation (I₀ ∪ (I \ I₀))).move g, g • gamma_condition W (coordinate_projection_probabilistic_independence_bounds (I \ I₀)), hB', ⟨I', ?_⟩, ?_⟩
  · exact ((W_Z_satisfies_predicate (independent_family_measure.reindex_is_local (I \ I₀))).smul g).mono
      (fun ω ω' h => hI' (fun i hi => congrFun h ⟨i, hi⟩))
  · rw [I_decomposition hd, smul_add_distributive]
    simp only [partition_block.neg_2, partition_block.move, partition_block.image_finset_under_embedding_dense_module_evaluation, mul_one]

end additive_combinatorics_sieve
