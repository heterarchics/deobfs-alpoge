module

public import Proofs.shifted_distance_inner_product

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {Ξ x y z : M.F}

theorem witt_congruence_pair.identity_2 (Ξ x : M.F) : witt_congruence_pair Ξ x x :=
  le_antisymm ((busemann_le_dist Ξ x x).trans_eq (dist_self x)) (busemann_nonneg Ξ x x)
theorem witt_congruence_pair.symm (h : witt_congruence_pair Ξ x y) : witt_congruence_pair Ξ y x := (busemann_symm Ξ y x).trans h
theorem witt_congruence_pair.trans (h : witt_congruence_pair Ξ x y) (h' : witt_congruence_pair Ξ y z) : witt_congruence_pair Ξ x z :=
  le_antisymm ((busemann_triangle_ineq Ξ x y z).trans_eq (by rw [h, h', add_zero])) (busemann_nonneg Ξ x z)
theorem witt_congruence_pair.smul (h : witt_congruence_pair Ξ x y) (c : ℝ≥0) : witt_congruence_pair Ξ (c • x) (c • y) := by
  unfold witt_congruence_pair at h ⊢
  rw [busemann_homogeneous, h, mul_zero]
theorem asymptotic_relation_iff_tendsto :
    witt_congruence_pair Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ busemann_as_limit_of_shifted_dist Ξ x y, fun h => tendsto_nhds_unique (busemann_as_limit_of_shifted_dist Ξ x y) h⟩
theorem witt_congruence_pair.busemann_eq_dist_under_isometry (h : witt_congruence_pair Ξ x y) (z : M.F) : shifted_distance_infimum Ξ x z = shifted_distance_infimum Ξ y z := by
  have h₁ := busemann_triangle_ineq Ξ x y z
  have h₂ := busemann_triangle_ineq Ξ y x z
  have h₃ : shifted_distance_infimum Ξ y x = 0 := h.symm
  unfold witt_congruence_pair at h
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
