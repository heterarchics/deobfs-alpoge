module

public import Proofs.transport_cost_inner_product

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {Ξ x y z : M.F}

theorem witt_congruence_pair.Le_refl (Ξ x : M.F) : witt_congruence_pair Ξ x x := shifted_equality_implies_parallel (t := 0) rfl
theorem witt_congruence_pair.symm (h : witt_congruence_pair Ξ x y) : witt_congruence_pair Ξ y x := (seminorm_symmetric_probabilistic_independence_bounds Ξ y x).trans h
theorem witt_congruence_pair.trans (h : witt_congruence_pair Ξ x y) (h' : witt_congruence_pair Ξ y z) : witt_congruence_pair Ξ x z :=
  le_antisymm ((seminorm_triangle_inequality_probabilistic_independence_bounds Ξ x y z).trans (by rw [h, h', add_zero])) (seminorm_nonneg_probabilistic_independence_bounds Ξ x z)
theorem witt_congruence_pair.smul (h : witt_congruence_pair Ξ x y) (c : ℝ≥0) : witt_congruence_pair Ξ (c • x) (c • y) := by rw [witt_congruence_pair, seminorm_homogeneous, h, mul_zero]
theorem parallel_iff_tendsto :
    witt_congruence_pair Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ seminorm_as_limit_of_shifted_distances Ξ x y, tendsto_nhds_unique (seminorm_as_limit_of_shifted_distances Ξ x y)⟩
theorem witt_congruence_pair.parallel_busemann_eq (h : witt_congruence_pair Ξ x y) (z : M.F) : transport_cost_probabilistic_independence_bounds Ξ x z = transport_cost_probabilistic_independence_bounds Ξ y z :=
  le_antisymm ((seminorm_triangle_inequality_probabilistic_independence_bounds Ξ x y z).trans (by rw [h, zero_add]))
    ((seminorm_triangle_inequality_probabilistic_independence_bounds Ξ y x z).trans (by rw [h.symm, zero_add]))

end entropy_decomposition_determinant.probabilistic_independence_bounds
