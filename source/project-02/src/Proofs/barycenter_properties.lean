module

public import Proofs.convex_projection_properties
import Proofs.katet_metric_midpoint

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.katet_metric_space.projection_barycenter_convexity
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

section h_section_16
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem weighted_centroid_distance_inequality (z : X) : dist z (choice_function_from_family s w x) ^ 2 + ∑ i ∈ s, w i * dist (choice_function_from_family s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 := (unit_ball_convex_decomposition s w x).choose_spec h0 h1 z

theorem barycenter_minimizes_weighted_squared_distance (z : X) : ∑ i ∈ s, w i * dist (choice_function_from_family s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (weighted_centroid_distance_inequality s w x h0 h1 z)

theorem barycenter_unique_minimizer {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (choice_function_from_family s w x) (x i) ^ 2) : b = choice_function_from_family s w x :=
  dist_sq_nonneg_eq_zero_projection_barycenter_convexity_2 (by linarith [weighted_centroid_distance_inequality s w x h0 h1 b])

theorem weighted_barycenter_in_convex_set {K : Set X} (hK : closed_convex_nonempty K) (hx : ∀ i ∈ s, x i ∈ K) : choice_function_from_family s w x ∈ K := by
  have h : proj K (choice_function_from_family s w x) = choice_function_from_family s w x := by
    refine barycenter_unique_minimizer s w x h0 h1 (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi))
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) ((proj_pythagorean_inequality hK (choice_function_from_family s w x)).2 _ (hx i hi))
  rw [← h]
  exact proj_mem hK _

theorem isometry_commutes_barycenter {Y : Type*} [MetricSpace Y] [katet_metric_space Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (choice_function_from_family s w x) = choice_function_from_family s w fun i => f (x i) := by
  obtain ⟨b, hb⟩ := weighted_barycenter_in_convex_set s w (fun i => f (x i)) h0 h1 (isometry_range_totally_bounded hf) fun i _ => ⟨x i, rfl⟩
  refine barycenter_unique_minimizer s w (fun i => f (x i)) h0 h1 ?_
  rw [← hb]
  simp only [hf.dist_eq]
  exact barycenter_minimizes_weighted_squared_distance s w x h0 h1 b

theorem barycenter_distance_bound_convex_geometry_busemann (y : ι → X) : dist (choice_function_from_family s w x) (choice_function_from_family s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  set b := choice_function_from_family s w x with hb
  set c := choice_function_from_family s w y with hc
  refine sq_le_mul_imp_le_projection_barycenter_convexity (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  have h₁ := weighted_centroid_distance_inequality s w x h0 h1 c
  have h₂ := weighted_centroid_distance_inequality s w y h0 h1 b
  rw [← hb, dist_comm c b] at h₁
  rw [← hc] at h₂
  have h₃ : ∑ i ∈ s, (w i * dist b (y i) ^ 2 + w i * dist c (x i) ^ 2 - w i * dist b (x i) ^ 2 -
      w i * dist c (y i) ^ 2) ≤ ∑ i ∈ s, 2 * dist b c * (w i * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => by linarith [mul_le_mul_of_nonneg_left (quadratic_poly_def b c (x i) (y i)) (h0 i hi)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h₃
  linarith

theorem barycenter_reindex {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    choice_function_from_family t (fun k => w (e k)) (fun k => x (e k)) = choice_function_from_family s w x := by
  have hsum : ∀ F : ι → ℝ, ∑ k ∈ t, F (e k) = ∑ i ∈ s, F i := fun F => Finset.sum_equiv e he fun _ _ => rfl
  refine barycenter_unique_minimizer s w x h0 h1 ?_
  have h := barycenter_minimizes_weighted_squared_distance t (fun k => w (e k)) (fun k => x (e k)) (fun k hk => h0 _ ((he k).1 hk))
    ((hsum w).trans h1) (choice_function_from_family s w x)
  rwa [hsum fun i => w i * dist (choice_function_from_family s w x) (x i) ^ 2,
    hsum fun i => w i * dist (choice_function_from_family t (fun k => w (e k)) fun k => x (e k)) (x i) ^ 2] at h

end h_section_16

end entropy_decomposition_determinant.katet_metric_space.projection_barycenter_convexity
