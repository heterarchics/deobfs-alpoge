module

public import Proofs.convex_geometry_busemann
import Proofs.stewart_midpoint_symmetry
import Proofs.convex_geodesic_completeness

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace katet_metric_space
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

theorem geodesic_convexity_inequality_convex_geometry_busemann_2 (x y x' y' : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (convex_comb_preserved x y t) (convex_comb_preserved x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' :=
  geodesic_segment_properties.geodesic_convexity_inequality_convex_geometry_busemann_2 x y x' y' ht
theorem product_upper_set (x x' y y' : X) :
    dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' :=
  geodesic_segment_properties.product_upper_set x x' y y'
theorem geodesic_commutes_with_lipschitz_isometry {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f : X → Y} (hf : LipschitzWith 1 f)
    {x y : X} (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f (convex_comb_preserved x y t) = convex_comb_preserved (f x) (f y) t :=
  geodesic_segment_properties.geodesic_commutes_with_lipschitz_isometry hf h ht
theorem geodesic_distance_property (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist x (convex_comb_preserved x y t) = t * dist x y :=
  geodesic_segment_properties.geodesic_distance_property x y ht
theorem geodesic_dist_to_endpoint (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (convex_comb_preserved x y t) y = (1 - t) * dist x y :=
  geodesic_segment_properties.geodesic_dist_to_endpoint x y ht
theorem geodesic_uniqueness {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = convex_comb_preserved x y t :=
  geodesic_segment_properties.geodesic_uniqueness ht h₁ h₂
theorem midpoint_comm_x (x y : X) : mid x y = mid y x :=
  geodesic_segment_properties.midpoint_comm_x x y
theorem midpoint_distance_upper_bound_convex_geometry_busemann (x y z : X) :
    dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  geodesic_segment_properties.midpoint_distance_upper_bound_convex_geometry_busemann x y z
theorem geodesic_continuous_in_all_args {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ))
    (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => convex_comb_preserved (x i) (y i) (t i)) l (𝓝 (convex_comb_preserved a b τ)) :=
  geodesic_segment_properties.geodesic_continuous_in_all_args hx hy ht h hτ
theorem convexity_four_point_inequality (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  geodesic_segment_properties.convexity_four_point_inequality a b c d
theorem dist_sq_interpolation_formula {x y z : X} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h : dist z (convex_comb_preserved x y τ) ^ 2 =
    (1 - τ) * dist z x ^ 2 + τ * dist z y ^ 2 - τ * (1 - τ) * dist x y ^ 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (convex_comb_preserved z x s) (convex_comb_preserved z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2
        - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) :=
  geodesic_segment_properties.dist_sq_interpolation_formula hτ h hs ht
theorem geodesic_commutes_with_isometry {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f : X → Y} (hf : Isometry f)
    (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (convex_comb_preserved x y t) = convex_comb_preserved (f x) (f y) t :=
  geodesic_commutes_with_lipschitz_isometry hf.lipschitzWith (hf.dist_eq x y) ht
theorem geodesic_smul_comm {G : Type*} [SMul G X] [IsIsometricSMul G X] (g : G) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : g • convex_comb_preserved x y t = convex_comb_preserved (g • x) (g • y) t :=
  geodesic_commutes_with_isometry (isometry_smul X g) x y ht
theorem convex_set.convex_closure {K : Set X} (h : convex_set K) : convex_set (closure K) :=
  geodesic_segment_properties.closure_preserves_property h
theorem convex_set.convex_set_iInter {ι : Sort*} {K : ι → Set X} (h : ∀ i, convex_set (K i)) :
    convex_set (⋂ i, K i) := fun x hx y hy t ht =>
  Set.mem_iInter.2 fun i => h i x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i) t ht
theorem convex_set.convex_inter {K K' : Set X} (h : convex_set K) (h' : convex_set K') : convex_set (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩
theorem closed_convex_nonempty.convex_set_univ [Nonempty X] : closed_convex_nonempty (Set.univ : Set X) :=
  ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, Set.univ_nonempty⟩
theorem closed_convex_nonempty.convex_inter {K K' : Set X} (h : closed_convex_nonempty K) (h' : closed_convex_nonempty K') (ne : (K ∩ K').Nonempty) :
    closed_convex_nonempty (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.convex_inter h'.convex, ne⟩
theorem closed_convex_nonempty.convex_set_iInter {ι : Sort*} {K : ι → Set X} (h : ∀ i, closed_convex_nonempty (K i)) (ne : (⋂ i, K i).Nonempty) :
    closed_convex_nonempty (⋂ i, K i) :=
  ⟨isClosed_iInter fun i => (h i).closed, convex_set.convex_set_iInter fun i => (h i).convex, ne⟩
theorem equalizer_of_isometries_is_convex_convex_geometry_busemann_3 {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f g : X → Y} (hf : Isometry f)
    (hg : Isometry g) : convex_set {x | f x = g x} := fun x hx y hy t ht => by
  simp only [Set.mem_ofPred_eq, geodesic_commutes_with_isometry hf x y ht, geodesic_commutes_with_isometry hg x y ht, hx.out, hy.out]
theorem range_of_isometry_is_convex {Y : Type*} [MetricSpace Y] [katet_metric_space Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : closed_convex_nonempty (Set.range f) :=
  geodesic_segment_properties.range_of_isometry_is_convex hf
theorem closed_convex_nonempty.L_is_katet_metric_space {K : Set X} (h : closed_convex_nonempty K) : katet_metric_space K :=
  geodesic_segment_properties.property_implies_geodesic_segment_properties h
theorem closed_convex_nonempty.geodesic_in_subtype_eq_geodesic {K : Set X} (h : closed_convex_nonempty K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.L_is_katet_metric_space; convex_comb_preserved x y t : K) : X) = convex_comb_preserved (x : X) y t :=
  have := h.L_is_katet_metric_space; geodesic_commutes_with_isometry isometry_subtype_coe x y ht
omit [katet_metric_space X] in
theorem dense_midpoint_implies_complete [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : katet_metric_space X :=
  geodesic_segment_properties.dense_midpoint_implies_complete hD h
instance (priority := 100) inner_product_space_has {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : katet_metric_space E :=
  geodesic_segment_properties.inner_product_space_has
end katet_metric_space

end entropy_decomposition_determinant
