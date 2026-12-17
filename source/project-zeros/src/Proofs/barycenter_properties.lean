module

public import Proofs.convex_projection_properties
import Proofs.pi_lp2_metric_midpoint

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.katet_metric_space.projection_barycenter_convexity
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

section h_section_10
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem weighted_barycenter_optimality (z : X) : dist z (choice_function_from_family s w x) ^ 2 + ∑ i ∈ s, w i * dist (choice_function_from_family s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  (unit_ball_convex_cover s w x).choose_spec h0 h1 z

theorem barycenter_minimizes_weighted_variance (z : X) :
    ∑ i ∈ s, w i * dist (choice_function_from_family s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  linarith [weighted_barycenter_optimality s w x h0 h1 z, sq_nonneg (dist z (choice_function_from_family s w x))]

theorem barycenter_uniqueness {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (choice_function_from_family s w x) (x i) ^ 2) :
    b = choice_function_from_family s w x :=
  dist_sq_nonneg_eq_zero_projection_barycenter_convexity_3 (by linarith [weighted_barycenter_optimality s w x h0 h1 b])

theorem weighted_barycenter_in_convex_set {K : Set X} (hK : closed_convex_nonempty K) (hx : ∀ i ∈ s, x i ∈ K) : choice_function_from_family s w x ∈ K := by
  have hp := proj_pythagorean_inequality hK (choice_function_from_family s w x)
  have h : proj K (choice_function_from_family s w x) = choice_function_from_family s w x := by
    refine barycenter_uniqueness s w x h0 h1 (Finset.sum_le_sum fun i hi => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (h0 i hi)
    linarith [hp.2 (x i) (hx i hi), sq_nonneg (dist (choice_function_from_family s w x) (proj K (choice_function_from_family s w x)))]
  rw [← h]
  exact hp.1

theorem barycenter_isometry_commutes {Y : Type*} [MetricSpace Y] [katet_metric_space Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) :
    f (choice_function_from_family s w x) = choice_function_from_family s w fun i => f (x i) := by
  obtain ⟨c, hc⟩ := weighted_barycenter_in_convex_set s w (fun i => f (x i)) h0 h1 (range_of_isometry_is_convex hf) fun i _ => ⟨x i, rfl⟩
  refine barycenter_uniqueness s w _ h0 h1 ?_
  rw [← hc]
  simp only [hf.dist_eq]
  exact barycenter_minimizes_weighted_variance s w x h0 h1 c

theorem barycenter_lipschitz_convex_geometry_busemann (y : ι → X) :
    dist (choice_function_from_family s w x) (choice_function_from_family s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  have hx := weighted_barycenter_optimality s w x h0 h1 (choice_function_from_family s w y)
  have hy := weighted_barycenter_optimality s w y h0 h1 (choice_function_from_family s w x)
  have key : ∑ i ∈ s, w i * (dist (choice_function_from_family s w y) (x i) ^ 2 + dist (choice_function_from_family s w x) (y i) ^ 2 -
      dist (choice_function_from_family s w x) (x i) ^ 2 - dist (choice_function_from_family s w y) (y i) ^ 2) ≤
      ∑ i ∈ s, w i * (2 * dist (choice_function_from_family s w x) (choice_function_from_family s w y) * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (by linarith [product_upper_set (choice_function_from_family s w x) (choice_function_from_family s w y) (x i) (y i)]) (h0 i hi)
  have hr : ∑ i ∈ s, w i * (2 * dist (choice_function_from_family s w x) (choice_function_from_family s w y) * dist (x i) (y i)) =
      2 * dist (choice_function_from_family s w x) (choice_function_from_family s w y) * ∑ i ∈ s, w i * dist (x i) (y i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key
  rw [dist_comm (choice_function_from_family s w y)] at hx
  refine le_of_sq_le_mul (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  linarith

theorem barycenter_reindex_invariance {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    choice_function_from_family t (fun k => w (e k)) (fun k => x (e k)) = choice_function_from_family s w x := by
  have k_nonneg : ∀ k ∈ t, 0 ≤ w (e k) := fun k hk => h0 _ ((he k).1 hk)
  have h_coeff_eq_5 : ∑ k ∈ t, w (e k) = 1 := by
    rw [← h1]
    exact Finset.sum_equiv e he fun _ _ => rfl
  have hs : ∀ z : X, ∑ k ∈ t, w (e k) * dist z (x (e k)) ^ 2 = ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
    fun z => Finset.sum_equiv e he fun _ _ => rfl
  refine barycenter_uniqueness s w x h0 h1 ?_
  rw [← hs, ← hs]
  exact barycenter_minimizes_weighted_variance t (fun k => w (e k)) (fun k => x (e k)) k_nonneg h_coeff_eq_5 (choice_function_from_family s w x)

end h_section_10

end entropy_decomposition_determinant.katet_metric_space.projection_barycenter_convexity
