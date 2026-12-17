module

public import Proofs.busemann_geodesic_convexity

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace katet_metric_space
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [katet_metric_space X]

theorem curve_continuity (γ : ℝ≥0 → X) (s : ℝ≥0) : midpoint_convex_function fun n => busemann_approx γ n s := by
  intro x y t ht
  have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 x y (γ s) ht
  have height_of_finite_family_nonneg : 0 ≤ t := ht.1
  have height_eq_one_when_in_ring : 0 ≤ 1 - t := by linarith [ht.2]
  have hk : 0 ≤ t * (1 - t) * dist x y ^ 2 := by positivity
  simp only [busemann_approx]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [dist_comm x, dist_comm y, dist_comm (convex_comb_preserved x y t)]
  nlinarith

theorem lipschitz_path.curve_property_preservation (h : lipschitz_path γ c) : midpoint_convex_function (eval_right_branch γ) := by
  intro x y t ht
  have hl := ((h.busemann_convergence x).const_mul (1 - t)).add ((h.busemann_convergence y).const_mul t)
  exact le_of_tendsto_of_tendsto' hl (h.busemann_convergence (convex_comb_preserved x y t))
    fun s => curve_continuity γ s x y t ht

end katet_metric_space
end entropy_decomposition_determinant
