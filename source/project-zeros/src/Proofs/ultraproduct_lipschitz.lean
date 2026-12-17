module

public import Proofs.ultraproduct_pseudometric
public import Proofs.convex_projection_geometry_2
import Proofs.ultraproduct_convexity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    [∀ i, katet_metric_space (X i)] (o : ∀ i, X i) (s : I → ℝ) : katet_metric_space (ultraproduct_metric_quotient 𝒰 X o s) :=
  ultraproduct_completeness.ultraproduct_is_nonempty
namespace ultraproduct_metric_quotient
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricSpace (Y i)] {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
theorem exists_lifted_phi (f : ∀ i, X i → Y i) (K : ℝ≥0) (hf : ∀ i, LipschitzWith K (f i))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : ultraproduct_metric_quotient 𝒰 X o s → ultraproduct_metric_quotient 𝒰 Y o' s, LipschitzWith K F ∧
      ∀ (x : ultrafilter_bounded_data 𝒰 X o s) (y : ultrafilter_bounded_data 𝒰 Y o' s), (∀ i, y.val i = f i (x.val i)) →
        F (mk x) = mk y := by
  have hf' : ∀ᶠ i in (𝒰 : Filter I), ∀ a b,
      |s i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b) :=
    Eventually.of_forall fun i a b => by
      calc |s i| * dist (f i a) (f i b) ≤ |s i| * (K * dist a b) :=
            mul_le_mul_of_nonneg_left ((hf i).dist_le_mul a b) (abs_nonneg _)
        _ = K * (|s i| * dist a b) := by ring
  obtain ⟨F, hF, -, main_conjunction_third_group_holds⟩ := ultraproduct_completeness.lipschitz_map_induced_on_quotient f K hf' ho
  exact ⟨F, hF, fun x y hxy => main_conjunction_third_group_holds x y (Eventually.of_forall hxy)⟩
theorem ultraproduct_convex_comb [∀ i, katet_metric_space (X i)] (x y z : ultrafilter_bounded_data 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = katet_metric_space.convex_comb_preserved (x.val i) (y.val i) t) :
    katet_metric_space.convex_comb_preserved (mk x) (mk y) t = mk z :=
  (ultraproduct_completeness.geodesic_point_characterization ht fun p => ultraproduct_completeness.convexity_inequality_ultraproduct x y z ht h p).symm
theorem ultraproduct_mk_surjective : Function.Surjective (mk : ultrafilter_bounded_data 𝒰 X o s → ultraproduct_metric_quotient 𝒰 X o s) :=
  SeparationQuotient.surjective_mk
theorem lift_distance_convergence (x y : ultrafilter_bounded_data 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) :=
  ultraproduct_completeness.lift_distance_convergence x y
theorem eq_iff_tendsto_zero {x y : ultrafilter_bounded_data 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) :=
  ultraproduct_completeness.eq_iff_tendsto_zero
theorem mk_eq_of_eventually_eq {x y : ultrafilter_bounded_data 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) :
    mk x = mk y :=
  ultraproduct_completeness.mk_eq_of_eventually_eq h
theorem lipschitz_map_induced_on_quotient {s' : I → ℝ} (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : ultraproduct_metric_quotient 𝒰 X o s → ultraproduct_metric_quotient 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : ultrafilter_bounded_data 𝒰 X o s, ∃ y : ultrafilter_bounded_data 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : ultrafilter_bounded_data 𝒰 X o s) (y : ultrafilter_bounded_data 𝒰 Y o' s'),
        (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) → F (mk x) = mk y :=
  ultraproduct_completeness.lipschitz_map_induced_on_quotient f K hf ho
theorem ultraproduct_convex_comb_exists [∀ i, katet_metric_space (X i)] (x y : ultrafilter_bounded_data 𝒰 X o s) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : ultrafilter_bounded_data 𝒰 X o s, ∀ i, z.val i = katet_metric_space.convex_comb_preserved (x.val i) (y.val i) t :=
  ultraproduct_completeness.ultraproduct_convex_comb_exists x y ht
end ultraproduct_metric_quotient

end entropy_decomposition_determinant
