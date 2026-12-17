module

public import Proofs.busemann_function_geodesic

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace katet_metric_space
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [katet_metric_space X]

theorem approximation_of_path (γ : ℝ≥0 → X) (s : ℝ≥0) : midpoint_convex_function fun n => bregman_divergence_proxy γ n s := by
  intro x y t ht
  have cn := convex_combination_distance_bound_convex_geometry_busemann_2 x y (γ s) ht
  have drop : 0 ≤ t * (1 - t) * dist x y ^ 2 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  simp only [bregman_divergence_proxy, ← mul_div_assoc, ← add_div, dist_comm _ (γ s)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

theorem lipschitz_path.approximation_from_bound (h : lipschitz_path γ c) : midpoint_convex_function (eval_right_branch γ) := fun x y t ht =>
  le_of_tendsto_of_tendsto' (((h.busemann_convergence x).const_mul _).add ((h.busemann_convergence y).const_mul _))
    (h.busemann_convergence _) fun s => approximation_of_path γ s x y t ht

end katet_metric_space
end entropy_decomposition_determinant
