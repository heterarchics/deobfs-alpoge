module

public import Proofs.katet_metric_space
import Proofs.segment_distance_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace katet_metric_space
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

theorem ultraproduct_geodesic_existence (x y : X) (t : ℝ) : ∃ p : X, t ∈ Set.Icc (0:ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  geodesic_segment_properties.segment_point_existence_geodesic_segment_properties_2 x y t
def is_isometric_embedding_convex_comb (x y : X) (t : ℝ) : X := (ultraproduct_geodesic_existence x y t).choose
def mid (x y : X) : X := is_isometric_embedding_convex_comb x y (1 / 2)
theorem convex_combination_distance_bound_convex_geometry_busemann_2 (x y z : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist z (is_isometric_embedding_convex_comb x y t) ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (ultraproduct_geodesic_existence x y t).choose_spec ht z
def convex_set (K : Set X) : Prop := ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, is_isometric_embedding_convex_comb x y t ∈ K
def midpoint_convex_function (f : X → ℝ) : Prop :=
  ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1, (1 - t) * f x + t * f y ≤ f (is_isometric_embedding_convex_comb x y t)
structure closed_convex_nonempty (K : Set X) : Prop where
  closed : IsClosed K
  convex : convex_set K
  ne : K.Nonempty
def iterative_convex_combination (x : ℕ → X) : ℕ → X
  | 0 => x 0
  | n + 1 => is_isometric_embedding_convex_comb (iterative_convex_combination x n) (x (n + 1)) (1 / (n + 2))
def lipschitz_path (γ : ℝ≥0 → X) (c : ℝ) : Prop := ∀ s t, dist (γ s) (γ t) = c * |(s:ℝ) - t|
def eval_right_branch (γ : ℝ≥0 → X) (n : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 => (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)
end katet_metric_space

end entropy_decomposition_determinant
