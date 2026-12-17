module
public import Proofs.capped_ratio_index
public import Proofs.independent_set_indicator

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] (I₀ : Finset pair_index_type_entropy_decomposition_determinant)

def approximation_within_eta (η : ℝ) (u : W.M.F) : Prop := dist u (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) ≤ η

variable {I₀}

theorem fixed_point_zero_approximation {u : W.M.F} (hu : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) u) : approximation_within_eta I₀ 0 u := by
  have hc := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (coordinate_projection_probabilistic_independence_bounds I₀)
  unfold approximation_within_eta preserves_truncation
  rw [proj_of_mem_eq_self (hc.1.closed_convex_cone_implies_closed_convex_nonempty hc.2) hu, dist_self]

theorem approximation_within_eta.box {η η' : ℝ} {u u' : W.M.F} (hu : approximation_within_eta I₀ η u) (hu' : approximation_within_eta I₀ η' u') :
    approximation_within_eta I₀ (η + η') (u ⊞₂ u') := by
  have hc := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (coordinate_projection_probabilistic_independence_bounds I₀)
  have hC := hc.1.closed_convex_cone_implies_closed_convex_nonempty hc.2
  unfold approximation_within_eta at *
  calc dist (u ⊞₂ u') (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (u ⊞₂ u'))
      ≤ dist (u ⊞₂ u') (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u ⊞₂ preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u') :=
        proj_minimizes_distance_convex_geometry_busemann hC _ (hc.1.box _ (proj_mem hC u) _ (proj_mem hC u'))
    _ ≤ dist u (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) + dist u' (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u') := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _
    _ ≤ η + η' := add_le_add hu hu'

theorem approximation_within_eta.smul {η : ℝ} {u : W.M.F} (hu : approximation_within_eta I₀ η u) (c : ℝ≥0) : approximation_within_eta I₀ (c * η) (c • u) := by
  have hc := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (coordinate_projection_probabilistic_independence_bounds I₀)
  have hC := hc.1.closed_convex_cone_implies_closed_convex_nonempty hc.2
  unfold approximation_within_eta at *
  calc dist (c • u) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (c • u)) ≤ dist (c • u) (c • preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) :=
        proj_minimizes_distance_convex_geometry_busemann hC _ (hc.1.smul c _ (proj_mem hC u))
    _ = c * dist u (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) := normed_smul_metric_space.dist_smul_nnreal c _ _
    _ ≤ c * η := mul_le_mul_of_nonneg_left hu c.coe_nonneg

theorem approximation_within_eta.mono {η η' : ℝ} {u : W.M.F} (hu : approximation_within_eta I₀ η u) (h : η ≤ η') : approximation_within_eta I₀ η' u :=
  le_trans hu h

variable {g : equiv_relabeling_as_monodromy_matrix}

theorem orthogonality_under_reindexing (hg : loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) (g • indexed_module_construction W I₀) := by
  have h := pairing_holds (W := W) I₀
  have e : g • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀) = gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀) := by rw [W_equivariance g (independent_family_measure.reindex_is_local I₀), hg]
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair at *
  rw [← e, ← smul_add_distributive, h, smul_zero_eq_zero_indexed_family_kernel_3]

theorem opposite_elements_under_reindexing (hg : loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) {u : W.M.F} (hu : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) u) :
    valid_params_probabilistic_independence_bounds (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) (g • indexed_module_construction W I₀) u := by
  have hl : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I₀ u := hu.indep_implies_determined (independent_family_measure.depends_on_projection I₀)
  have hp : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) (indexed_module_construction W I₀) u := independent_set_indicator_nonneg hl
  have hu' : g • u = u := hu g hg
  have h2 : fin_sum_inclusion u (indexed_module_construction W I₀) = fin_sum_inclusion (g • u) (g • indexed_module_construction W I₀) := (smul_preserves_distance g _ _).symm
  rw [hu'] at h2
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at hp ⊢
  rw [← h2]
  exact hp

theorem binary_op_commutes_with_reindexing (hg : loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) {u : W.M.F} (hu : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) u) (θ : ℝ≥0) :
    u ⊞₂ θ • (g • indexed_module_construction W I₀) = g • (u ⊞₂ θ • indexed_module_construction W I₀) := by
  rw [smul_add_distributive, hu g hg, smul_comm g θ (indexed_module_construction W I₀)]

theorem binary_op_half_shift_identity (hg : loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) {u : W.M.F} (hu : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) u) (e : ℝ≥0) :
    (u ⊞₂ (1 / 2 : ℝ≥0) • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) ⊞₂ (1 / 2 + e) • (g • indexed_module_construction W I₀) = u ⊞₂ e • (g • indexed_module_construction W I₀) := by
  have h : gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀) ⊞₂ g • indexed_module_construction W I₀ = 0 := orthogonality_under_reindexing hg
  have hpu := opposite_elements_under_reindexing hg hu
  have hF : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) (g • indexed_module_construction W I₀) (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) := opposite_elements_under_reindexing hg (W_Z_satisfies_predicate (independent_family_measure.reindex_is_local I₀))
  have hx : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) (g • indexed_module_construction W I₀) (u ⊞₂ (1 / 2 : ℝ≥0) • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) :=
    valid_params_probabilistic_independence_bounds.box h hpu (hF.smul _)
  have h1 := (valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility h hpu 0 (1 / 2)).2
  rw [zero_add, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right] at h1
  have h' : g • indexed_module_construction W I₀ ⊞₂ gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀) = 0 := by rw [normed_smul_metric_space.op_commutativity]; exact h
  have h2 := (valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility h' hx.symm (1 / 2) e).1
  rw [← h2, h1]

end additive_combinatorics_sieve
