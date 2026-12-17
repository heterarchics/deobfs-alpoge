module

public import Proofs.convex_projection_geometry_2
import Proofs.boolean_energy_split
import Proofs.convex_fixed_point_projection
import Proofs.curve_midpoint_convexity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace katet_metric_space
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

theorem flip_triangle_inequality (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 :=
  energy_le_diameter x
theorem group_averaging_contraction {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X)
    (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (iterative_convex_combination (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) :=
  sum_averaging_dist_sq_bound y n
theorem projection_triangle_inequality_convex_geometry_busemann {K : Set X} (h : closed_convex_nonempty K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have hq := (proj_pythagorean_inequality h y).2 (proj K u) (proj_mem h u)
  have vec_dot_prop := product_upper_set u y (proj K u) (proj K y)
  have hb : dist (proj K u) (proj K y) ≤ dist u y := by
    simpa [dist_comm] using (proj_is_lipschitz_one h).dist_le_mul u y
  rw [dist_comm (proj K y) (proj K u)] at hq
  nlinarith [sq_nonneg (dist u y - dist (proj K u) (proj K y)), dist_comm y (proj K u)]
theorem projection_intersection_subadditivity {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : pair_sum_zero_structure K) (y : X)
    (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have hb := h.proj_mem S T (proj (K T) y) (proj_mem (h.cc T) y)
  have h1 := proj_minimizes_distance_convex_geometry_busemann (h.cc (S ∩ T)) y hb
  have h2 := projection_triangle_inequality_convex_geometry_busemann (h.cc S) y (proj (K T) y)
  exact (pow_le_pow_left₀ dist_nonneg h1 2).trans h2
theorem geodesic_has_image_in_target {γ : ℝ≥0 → X} {c : ℝ} (h : lipschitz_path γ c) : midpoint_convex_function (eval_right_branch γ) :=
  h.curve_property_preservation
theorem midpoint_distance_bound_convex_geometry_busemann {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (iterative_convex_combination x n) (iterative_convex_combination y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [iterative_avg_succ, iterative_avg_succ]
    have hm := one_over_n_plus_two_in_unit_interval n
    refine (geodesic_convexity_inequality_convex_geometry_busemann_2 _ _ _ _ hm).trans ?_
    have a := ih fun i hi => h i (by omega)
    have b := h (n + 1) le_rfl
    nlinarith [hm.1, hm.2]
theorem midpoint_stays_in_convex_set {K : Set X} (hK : convex_set K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    iterative_convex_combination x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [iterative_avg_succ]
    exact hK _ (ih fun i hi => h i (by omega)) _ (h (n + 1) le_rfl) _ (one_over_n_plus_two_in_unit_interval n)
theorem isometry_commutes_with_midpoint {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f : X → Y} (hf : Isometry f)
    (x : ℕ → X) (n : ℕ) :
    f (iterative_convex_combination x n) = iterative_convex_combination (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterative_avg_succ, iterative_avg_succ, geodesic_commutes_with_isometry hf _ _ (one_over_n_plus_two_in_unit_interval n), ih]
theorem midpoint_convergence_bound {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (iterative_convex_combination x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤
      dist (iterative_convex_combination x i) (x (i + 1)) ^ 2) :
    dist (iterative_convex_combination x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero =>
    simpa [iterative_convex_combination] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    have hD := ih (fun i hi => hr i (by omega)) fun i hi => h i (by omega)
    have hs := convex_combination_distance_bound_convex_geometry_busemann_3 (one_over_n_plus_two_in_unit_interval n) (h n (by omega))
    have hu := pow_le_pow_left₀ dist_nonneg (hr (n + 1) le_rfl) 2
    rw [iterative_avg_succ]
    have := recursive_bound_propagation n hD (hs.trans (by gcongr))
    simpa using this
end katet_metric_space

end entropy_decomposition_determinant
