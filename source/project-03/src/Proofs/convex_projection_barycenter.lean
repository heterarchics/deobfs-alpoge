module

public import Proofs.geodesic_convexity
import Proofs.strong_convexity_minimizer

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace katet_metric_space
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

theorem projection_exists (K : Set X) (x : X) : ∃ p : X, closed_convex_nonempty K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := projection_barycenter_convexity.projection_exists K x
def proj (K : Set X) (x : X) : X := (projection_exists K x).choose
theorem unit_ball_convex_decomposition {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := projection_barycenter_convexity.unit_ball_convex_decomposition s w x
def choice_function_from_family {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : X :=
  (unit_ball_convex_decomposition s w x).choose
structure pair_sum_zero_structure {r : Type} [DecidableEq r] (K : Finset r → Set X) : Prop where
  cc : ∀ S, closed_convex_nonempty (K S)
  inter : ∀ S T, K S ∩ K T = K (S ∩ T)
  proj_mem : ∀ S T, ∀ y ∈ K T, proj (K S) y ∈ K (S ∩ T)
end katet_metric_space

end entropy_decomposition_determinant
