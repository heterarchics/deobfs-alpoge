module

public import Proofs.convex_projection_geometry
import Proofs.boolean_energy_recursion
import Proofs.iterative_convexity_bound
import Proofs.path_approximation_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace katet_metric_space
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

private theorem proj_triangle_inequality {K : Set X} (h : closed_convex_nonempty K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have four := geodesic_four_point_inequality u (proj K u) (proj K y) y
  have angle := (proj_pythagorean_inequality h y).2 _ (proj_mem h u)
  rw [dist_comm (proj K u) y, dist_comm (proj K u) (proj K y), dist_comm (proj K y) y, dist_comm y u] at four
  linarith

theorem boolean_flip_distance_bound (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 := bound_leq_upper_bound x
theorem group_action_fixed_point_bound {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (iterative_convex_combination (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := averaging_distance_bound y n
theorem proj_intersection_subadditivity {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : pair_sum_zero_structure K) (y : X) (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have mem := h.proj_mem S T _ (proj_mem (h.cc T) y)
  exact (pow_le_pow_left₀ dist_nonneg (proj_le_any_point_in_set (h.cc _) y mem) 2).trans (proj_triangle_inequality (h.cc S) y _)
theorem seminorm_is_bounded {γ : ℝ≥0 → X} {c : ℝ} (h : lipschitz_path γ c) : midpoint_convex_function (eval_right_branch γ) := h.approximation_from_bound
theorem proj_triangle_inequality_public {K : Set X} (h : closed_convex_nonempty K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := proj_triangle_inequality h u y
theorem iterative_map_lipschitz {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (iterative_convex_combination x n) (iterative_convex_combination y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have hα := one_div_n_plus_two_in_unit_interval n
    have project_from_sum := mul_le_mul_of_nonneg_left (ih fun i hi => h i (hi.trans n.le_succ)) (sub_nonneg.2 hα.2)
    have new := mul_le_mul_of_nonneg_left (h _ le_rfl) hα.1
    refine (geodesic_convexity_inequality_convex_geometry_busemann_2 _ _ _ _ hα).trans ?_
    linarith
theorem iterative_map_stays_in_set {K : Set X} (hK : convex_set K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    iterative_convex_combination x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact hK _ (ih fun i hi => h i (hi.trans n.le_succ)) _ (h _ le_rfl) _ (one_div_n_plus_two_in_unit_interval n)
theorem iterative_map_commutes_with_isometry {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f : X → Y} (hf : Isometry f) (x : ℕ → X) (n : ℕ) :
    f (iterative_convex_combination x n) = iterative_convex_combination (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterative_avg_succ, iterative_avg_succ, isometry_preserves_geodesic_convex_geometry_busemann hf _ _ (one_div_n_plus_two_in_unit_interval n), ih]
theorem iterative_map_distance_decay {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (iterative_convex_combination x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤ dist (iterative_convex_combination x i) (x (i + 1)) ^ 2) :
    dist (iterative_convex_combination x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero => simpa [iterative_convex_combination] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    refine convex_bound_inductive_step n (ih (fun i hi => hr i (hi.trans n.le_succ)) fun i hi => h i (hi.trans n.lt_succ_self)) ?_
    refine (geodesic_convexity_inequality_convex_geometry_busemann_3 (one_div_n_plus_two_in_unit_interval n) (h n n.lt_succ_self)).trans ?_
    gcongr
    exact hr _ le_rfl
end katet_metric_space

end entropy_decomposition_determinant
