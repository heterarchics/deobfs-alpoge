module

public import Proofs.geodesic_convexity

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.ultraproduct_completeness
open katet_metric_space

theorem geodesic_uniqueness_via_convexity {X : Type*} [MetricSpace X] [katet_metric_space X] {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ z, dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) :
    p = holds_commutation_under_algebra_map x y t := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  refine geodesic_uniqueness ht (abs_le_of_sq_le_sq' ?_ (mul_nonneg ht.1 dist_nonneg)).2
    (abs_le_of_sq_le_sq' ?_ (mul_nonneg ht' dist_nonneg)).2
  · have hx := h x
    rw [dist_self] at hx
    exact hx.trans_eq (by ring)
  · have hy := h y
    rw [dist_self, dist_comm y p, dist_comm y x] at hy
    exact hy.trans_eq (by ring)

end entropy_decomposition_determinant.ultraproduct_completeness
