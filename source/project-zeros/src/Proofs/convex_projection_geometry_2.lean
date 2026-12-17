module

public import Proofs.convex_projection_geometry
import Proofs.fixed_point_compact_action

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace katet_metric_space
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

theorem proj_pythagorean_inequality {K : Set X} (h : closed_convex_nonempty K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  projection_barycenter_convexity.proj_pythagorean_inequality h x
theorem proj_mem {K : Set X} (h : closed_convex_nonempty K) (x : X) : proj K x ∈ K :=
  projection_barycenter_convexity.proj_mem h x
theorem weighted_barycenter_optimality [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (z : X) :
    dist z (choice_function_from_family s w x) ^ 2 + ∑ i ∈ s, w i * dist (choice_function_from_family s w x) (x i) ^ 2 ≤
      ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  projection_barycenter_convexity.weighted_barycenter_optimality s w x h0 h1 z
theorem proj_minimizes_distance_convex_geometry_busemann {K : Set X} (h : closed_convex_nonempty K) (x : X) {y : X} (hy : y ∈ K) :
    dist x (proj K x) ≤ dist x y :=
  projection_barycenter_convexity.proj_minimizes_distance_convex_geometry_busemann h x hy
theorem proj_unique_by_distance {K : Set X} (h : closed_convex_nonempty K) {x p : X} (hp : p ∈ K)
    (hd : dist x p ≤ dist x (proj K x)) : p = proj K x :=
  projection_barycenter_convexity.proj_unique_by_distance h hp hd
theorem proj_of_mem_eq_self {K : Set X} (h : closed_convex_nonempty K) {x : X} (hx : x ∈ K) : proj K x = x :=
  projection_barycenter_convexity.proj_of_mem_eq_self h hx
theorem proj_subset_compat {K K' : Set X} (h : closed_convex_nonempty K) (h' : closed_convex_nonempty K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  projection_barycenter_convexity.proj_subset_compat h h' hs hx
theorem isometry_commutes_with_projection_convex_geometry_busemann {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : closed_convex_nonempty K) (x : X) : f (proj K x) = proj (f '' K) (f x) :=
  projection_barycenter_convexity.isometry_commutes_with_projection_convex_geometry_busemann hf h x
theorem proj_is_lipschitz_one {K : Set X} (h : closed_convex_nonempty K) : LipschitzWith 1 (proj K) :=
  projection_barycenter_convexity.proj_is_lipschitz_one h
theorem exists_fixed_point_near_orbit {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x : X) (r : ℝ)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  projection_barycenter_convexity.exists_fixed_point_near_orbit x r h
theorem fixedPoints_is_compact {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : closed_convex_nonempty (MulAction.fixedPoints G X) :=
  projection_barycenter_convexity.fixedPoints_is_compact h
theorem proj_antitone_tendsto {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, closed_convex_nonempty (K n)) (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  projection_barycenter_convexity.proj_antitone_tendsto h hK ne x
theorem proj_monotone_tendsto {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, closed_convex_nonempty (K n)) (hK : Monotone K) (x : X) : closed_convex_nonempty (closure (⋃ n, K n)) ∧
      Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) :=
  ⟨projection_barycenter_convexity.monotone_union_closure_convex h hK, projection_barycenter_convexity.proj_monotone_tendsto h hK x⟩
theorem fixed_point_projection_bound_convex_geometry_busemann {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K : Set X}
    (hK : closed_convex_nonempty K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  projection_barycenter_convexity.fixed_point_projection_bound_convex_geometry_busemann hK x r hx h
section h_section_10
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
theorem weighted_barycenter_in_convex_set {K : Set X} (hK : closed_convex_nonempty K) (hx : ∀ i ∈ s, x i ∈ K) : choice_function_from_family s w x ∈ K :=
  projection_barycenter_convexity.weighted_barycenter_in_convex_set s w x h0 h1 hK hx
theorem barycenter_isometry_commutes {Y : Type*} [MetricSpace Y] [katet_metric_space Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) : f (choice_function_from_family s w x) = choice_function_from_family s w fun i => f (x i) :=
  projection_barycenter_convexity.barycenter_isometry_commutes s w x h0 h1 hf
theorem barycenter_lipschitz_convex_geometry_busemann (y : ι → X) :
    dist (choice_function_from_family s w x) (choice_function_from_family s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) :=
  projection_barycenter_convexity.barycenter_lipschitz_convex_geometry_busemann s w x h0 h1 y
theorem barycenter_reindex_invariance {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    choice_function_from_family t (fun k => w (e k)) (fun k => x (e k)) = choice_function_from_family s w x :=
  projection_barycenter_convexity.barycenter_reindex_invariance s w x h0 h1 t e he
end h_section_10
theorem uniform_barycenter_is_fixed_point_projection [Nonempty X] {G : Type*} [Group G] [Fintype G] [MulAction G X]
    [IsIsometricSMul G X] (y : X) :
    choice_function_from_family Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y :=
  projection_barycenter_convexity.uniform_barycenter_is_fixed_point_projection y
end katet_metric_space

end entropy_decomposition_determinant
