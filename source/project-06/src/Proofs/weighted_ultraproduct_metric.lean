module

public import Proofs.ultraproduct_weighted_pseudometric
public import Proofs.convex_projection_geometry
import Proofs.ultraproduct_geodesic_completeness

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, katet_metric_space (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : katet_metric_space (ultraproduct_metric_quotient 𝒰 X o s) := ultraproduct_completeness.ultraproduct_is_complete
namespace ultraproduct_metric_quotient
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
theorem exists_map_indexed (f : ∀ i, X i → Y i) (K : ℝ≥0) (hf : ∀ i, LipschitzWith K (f i))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : ultraproduct_metric_quotient 𝒰 X o s → ultraproduct_metric_quotient 𝒰 Y o' s, LipschitzWith K F ∧
      ∀ (x : ultrafilter_bounded_data 𝒰 X o s) (y : ultrafilter_bounded_data 𝒰 Y o' s), (∀ i, y.val i = f i (x.val i)) → F (mk x) = mk y := by
  obtain ⟨F, hF, -, main_conjunction_third_group_holds⟩ := ultraproduct_completeness.lipschitz_map_on_ultraproduct (s := s) (s' := s) f K (.of_forall fun i a b => by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ((hf i).dist_le_mul a b) (abs_nonneg _)) ho
  exact ⟨F, hF, fun x y hy => main_conjunction_third_group_holds x y (.of_forall hy)⟩
theorem ultraproduct_geodesic_compatibility [∀ i, katet_metric_space (X i)] (x y z : ultrafilter_bounded_data 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = katet_metric_space.is_isometric_embedding_convex_comb (x.val i) (y.val i) t) : katet_metric_space.is_isometric_embedding_convex_comb (mk x) (mk y) t = mk z :=
  (ultraproduct_completeness.geodesic_uniqueness_via_convexity ht (ultraproduct_completeness.convexity_inequality_geodesic x y z ht h)).symm
theorem ultraproduct_mk_surjective : Function.Surjective (mk : ultrafilter_bounded_data 𝒰 X o s → ultraproduct_metric_quotient 𝒰 X o s) :=
  SeparationQuotient.surjective_mk
theorem distance_tendsto (x y : ultrafilter_bounded_data 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) := ultraproduct_completeness.distance_tendsto x y
theorem eq_iff_tendsto_zero {x y : ultrafilter_bounded_data 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) := ultraproduct_completeness.eq_iff_tendsto_zero
theorem eventually_eq_implies_mk_eq {x y : ultrafilter_bounded_data 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) : mk x = mk y :=
  ultraproduct_completeness.eventually_eq_implies_mk_eq h
theorem lipschitz_map_on_ultraproduct {s' : I → ℝ} (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : ultraproduct_metric_quotient 𝒰 X o s → ultraproduct_metric_quotient 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : ultrafilter_bounded_data 𝒰 X o s, ∃ y : ultrafilter_bounded_data 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : ultrafilter_bounded_data 𝒰 X o s) (y : ultrafilter_bounded_data 𝒰 Y o' s'), (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) →
        F (mk x) = mk y := ultraproduct_completeness.lipschitz_map_on_ultraproduct f K hf ho
theorem ultraproduct_geodesic_existence [∀ i, katet_metric_space (X i)] (x y : ultrafilter_bounded_data 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : ultrafilter_bounded_data 𝒰 X o s, ∀ i, z.val i = katet_metric_space.is_isometric_embedding_convex_comb (x.val i) (y.val i) t := ultraproduct_completeness.ultraproduct_geodesic_existence x y ht
end ultraproduct_metric_quotient

end entropy_decomposition_determinant
