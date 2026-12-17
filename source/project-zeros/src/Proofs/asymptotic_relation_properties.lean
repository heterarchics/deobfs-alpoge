module

public import Proofs.shifted_distance_inner_product

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {Ξ x y z : M.F}

theorem corner_distance_structure.norm_self_le (Ξ x : M.F) : corner_distance_structure Ξ x x :=
  le_antisymm ((busemann_le_dist Ξ x x).trans_eq (dist_self x)) (busemann_nonneg Ξ x x)
theorem corner_distance_structure.symm (h : corner_distance_structure Ξ x y) : corner_distance_structure Ξ y x := (busemann_symm Ξ y x).trans h
theorem corner_distance_structure.trans (h : corner_distance_structure Ξ x y) (h' : corner_distance_structure Ξ y z) : corner_distance_structure Ξ x z :=
  le_antisymm ((busemann_triangle_ineq Ξ x y z).trans_eq (by rw [h, h', add_zero])) (busemann_nonneg Ξ x z)
theorem corner_distance_structure.smul (h : corner_distance_structure Ξ x y) (c : ℝ≥0) : corner_distance_structure Ξ (c • x) (c • y) := by
  unfold corner_distance_structure at h ⊢
  rw [busemann_homogeneous, h, mul_zero]
theorem asymptotic_relation_iff_tendsto :
    corner_distance_structure Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ busemann_as_limit_of_shifted_dist Ξ x y, fun h => tendsto_nhds_unique (busemann_as_limit_of_shifted_dist Ξ x y) h⟩
theorem corner_distance_structure.busemann_eq_dist_under_isometry (h : corner_distance_structure Ξ x y) (z : M.F) : shifted_distance_infimum Ξ x z = shifted_distance_infimum Ξ y z := by
  have h₁ := busemann_triangle_ineq Ξ x y z
  have h₂ := busemann_triangle_ineq Ξ y x z
  have h₃ : shifted_distance_infimum Ξ y x = 0 := h.symm
  unfold corner_distance_structure at h
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
