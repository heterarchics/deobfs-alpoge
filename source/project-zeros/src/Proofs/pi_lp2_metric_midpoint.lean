module

public import Proofs.geodesic_convexity_inequality
import Proofs.geodesic_point_characterization

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

private theorem dist_sq_piLp2_eq_sum_entropy_decomposition_determinant_3 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    (p q : PiLp 2 X) : dist p q ^ 2 = ∑ i, dist (p.ofLp i) (q.ofLp i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

instance {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, katet_metric_space (X i)] :
    katet_metric_space (PiLp 2 X) where
  triangle_ineq_x x y := ⟨WithLp.toLp 2 fun i => katet_metric_space.mid (x.ofLp i) (y.ofLp i), fun z => by
    simp only [dist_sq_piLp2_eq_sum_entropy_decomposition_determinant_3, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann _ _ _⟩

def scaled_metric_space (_c : {c : ℝ // 0 < c}) (X : Type*) := X
instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] : MetricSpace (scaled_metric_space c X) where
  dist x y := c.1 * dist (show X from x) (show X from y)
  dist_self x := mul_eq_zero_of_right _ (dist_self (α := X) x)
  dist_comm x y := congrArg (c.1 * ·) (dist_comm (α := X) x y)
  dist_triangle x y z := (mul_le_mul_of_nonneg_left (dist_triangle (α := X) x y z) c.2.le).trans_eq
    (mul_add _ _ _)
  eq_of_dist_eq_zero h := (dist_eq_zero (γ := X)).1 ((mul_eq_zero.1 h).resolve_left c.2.ne')

instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] [katet_metric_space X] :
    katet_metric_space (scaled_metric_space c X) where
  toCompleteSpace := (completeSpace_congr (α := X) (β := scaled_metric_space c X) (e := Equiv.refl X)
    (AntilipschitzWith.isUniformEmbedding (K := ⟨c.1⁻¹, (inv_pos.2 c.2).le⟩)
      (.of_le_mul_dist fun x y => (inv_mul_cancel_left₀ c.2.ne' (dist x y)).ge)
      (LipschitzWith.of_dist_le_mul (K := ⟨c.1, c.2.le⟩) fun _ _ => le_rfl).uniformContinuous)).1
    inferInstance
  triangle_ineq_x x y := ⟨katet_metric_space.mid (X := X) x y, fun z => by
    change (c.1 * _) ^ 2 ≤ ((c.1 * _) ^ 2 + (c.1 * _) ^ 2) / 2 - (c.1 * _) ^ 2 / 4
    nlinarith [mul_le_mul_of_nonneg_left (katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann (X := X) x y z) (sq_nonneg c.1)]⟩

namespace katet_metric_space

theorem midpoint_piLp2_componentwise_convex_geometry_busemann_3 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, katet_metric_space (X i)]
    (x y : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    (convex_comb_preserved x y t).ofLp i = convex_comb_preserved (x.ofLp i) (y.ofLp i) t := by
  rw [← ultraproduct_completeness.geodesic_point_characterization (p := WithLp.toLp 2 fun j => convex_comb_preserved (x.ofLp j) (y.ofLp j) t)
    ht fun z => by
      simp only [dist_sq_piLp2_eq_sum_entropy_decomposition_determinant_3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => convex_combination_distance_bound_convex_geometry_busemann_2 _ _ _ ht]

theorem midpoint_scaled_metric_unchanged (c : {c : ℝ // 0 < c}) {X : Type*} [MetricSpace X] [katet_metric_space X] (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : convex_comb_preserved (X := scaled_metric_space c X) x y t = convex_comb_preserved (X := X) x y t :=
  (ultraproduct_completeness.geodesic_point_characterization (X := scaled_metric_space c X) ht fun z => by
    change (c.1 * _) ^ 2 ≤ (1 - t) * (c.1 * _) ^ 2 + t * (c.1 * _) ^ 2 - t * (1 - t) * (c.1 * _) ^ 2
    nlinarith [mul_le_mul_of_nonneg_left (convex_combination_distance_bound_convex_geometry_busemann_2 (X := X) x y z ht) (sq_nonneg c.1)]).symm

end katet_metric_space

end entropy_decomposition_determinant
