module

public import Proofs.convex_geometry_busemann
import Proofs.stewart_theorem_identity
import Proofs.totally_bounded_completeness

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace katet_metric_space
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

theorem geodesic_convexity_inequality_convex_geometry_busemann_2 (x y x' y' : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (holds_commutation_under_algebra_map x y t) (holds_commutation_under_algebra_map x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' :=
  geodesic_segment_properties.geodesic_convexity_inequality_convex_geometry_busemann_2 x y x' y' ht
theorem product_upper_set (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' :=
  geodesic_segment_properties.product_upper_set x x' y y'
theorem isometry_preserves_geodesics {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f : X → Y} (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (holds_commutation_under_algebra_map x y t) = holds_commutation_under_algebra_map (f x) (f y) t :=
  geodesic_segment_properties.isometry_preserves_geodesics hf h ht
theorem geodesic_dist_from_start (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist x (holds_commutation_under_algebra_map x y t) = t * dist x y :=
  geodesic_segment_properties.geodesic_dist_from_start x y ht
theorem geodesic_dist_to_end (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (holds_commutation_under_algebra_map x y t) y = (1 - t) * dist x y :=
  geodesic_segment_properties.geodesic_dist_to_end x y ht
theorem geodesic_uniqueness {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = holds_commutation_under_algebra_map x y t :=
  geodesic_segment_properties.geodesic_uniqueness ht h₁ h₂
theorem midpoint_symmetric_convex_geometry_busemann (x y : X) : mid x y = mid y x :=
  geodesic_segment_properties.midpoint_symmetric_convex_geometry_busemann x y
theorem midpoint_distance_inequality_convex_geometry_busemann (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  geodesic_segment_properties.midpoint_distance_inequality_convex_geometry_busemann x y z
theorem geodesic_tendsto {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => holds_commutation_under_algebra_map (x i) (y i) (t i)) l (𝓝 (holds_commutation_under_algebra_map a b τ)) :=
  geodesic_segment_properties.geodesic_tendsto hx hy ht h hτ
theorem geodesic_four_point_inequality (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  geodesic_segment_properties.geodesic_four_point_inequality a b c d
theorem stewart_two_point_distance_formula {x y z : X} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h : dist z (holds_commutation_under_algebra_map x y τ) ^ 2 =
    (1 - τ) * dist z x ^ 2 + τ * dist z y ^ 2 - τ * (1 - τ) * dist x y ^ 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (holds_commutation_under_algebra_map z x s) (holds_commutation_under_algebra_map z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) :=
  geodesic_segment_properties.stewart_two_point_distance_formula hτ h hs ht
theorem isometry_preserves_geodesic_convex_geometry_busemann {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f : X → Y} (hf : Isometry f) (x y : X)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (holds_commutation_under_algebra_map x y t) = holds_commutation_under_algebra_map (f x) (f y) t :=
  isometry_preserves_geodesics hf.lipschitz (hf.dist_eq x y) ht
theorem geodesic_smul_compat {G : Type*} [SMul G X] [IsIsometricSMul G X] (g : G) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : g • holds_commutation_under_algebra_map x y t = holds_commutation_under_algebra_map (g • x) (g • y) t := isometry_preserves_geodesic_convex_geometry_busemann (isometry_smul X g) x y ht
theorem convex_set.convex_closure {K : Set X} (h : convex_set K) : convex_set (closure K) :=
  geodesic_segment_properties.separable_closure_preserved h
theorem convex_set.convex_iInter_2 {ι : Sort*} {K : ι → Set X} (h : ∀ i, convex_set (K i)) : convex_set (⋂ i, K i) :=
  fun x hx y hy t ht => Set.mem_iInter.2 fun i => h i x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i) t ht
theorem convex_set.stab_inter {K K' : Set X} (h : convex_set K) (h' : convex_set K') : convex_set (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩
theorem closed_convex_nonempty.valid_parameters [Nonempty X] : closed_convex_nonempty (Set.univ : Set X) := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, by simp⟩
theorem closed_convex_nonempty.stab_inter {K K' : Set X} (h : closed_convex_nonempty K) (h' : closed_convex_nonempty K') (ne : (K ∩ K').Nonempty) : closed_convex_nonempty (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.stab_inter h'.convex, ne⟩
theorem closed_convex_nonempty.convex_iInter_2 {ι : Sort*} {K : ι → Set X} (h : ∀ i, closed_convex_nonempty (K i)) (ne : (⋂ i, K i).Nonempty) :
    closed_convex_nonempty (⋂ i, K i) := ⟨isClosed_iInter fun i => (h i).closed, .convex_iInter_2 fun i => (h i).convex, ne⟩
theorem equalizer_of_isometries_is_convex_convex_geometry_busemann_2 {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f g : X → Y} (hf : Isometry f)
    (hg : Isometry g) : convex_set {x | f x = g x} := fun x hx y hy t ht => by
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  rw [isometry_preserves_geodesic_convex_geometry_busemann hf x y ht, isometry_preserves_geodesic_convex_geometry_busemann hg x y ht, hx, hy]
theorem isometry_range_totally_bounded {Y : Type*} [MetricSpace Y] [katet_metric_space Y] [Nonempty X] {f : X → Y} (hf : Isometry f) :
    closed_convex_nonempty (Set.range f) :=
  geodesic_segment_properties.isometry_range_totally_bounded hf
theorem closed_convex_nonempty.gram_det_le_product_of_norms {K : Set X} (h : closed_convex_nonempty K) : katet_metric_space K :=
  geodesic_segment_properties.totally_bounded_implies_complete_space_instance h
theorem closed_convex_nonempty.subtype_geodesic_coercion {K : Set X} (h : closed_convex_nonempty K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.gram_det_le_product_of_norms; holds_commutation_under_algebra_map x y t : K) : X) = holds_commutation_under_algebra_map (x : X) y t :=
  haveI := h.gram_det_le_product_of_norms; isometry_preserves_geodesic_convex_geometry_busemann isometry_subtype_coe x y ht
omit [katet_metric_space X] in
theorem dense_approximation_implies_geodesic [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : katet_metric_space X :=
  geodesic_segment_properties.dense_approximation_implies_geodesic hD h
instance (priority := 100) inner_product_space_is {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : katet_metric_space E :=
  geodesic_segment_properties.inner_product_space_is
end katet_metric_space

end entropy_decomposition_determinant
