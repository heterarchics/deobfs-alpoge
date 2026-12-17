module

public import Proofs.ultrafilter_limit_diagonalization
public import Proofs.convex_geometry_busemann

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

structure ultrafilter_bounded_data {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) where
  val : ∀ i, X i
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (val i) (o i) ≤ C
namespace ultrafilter_bounded_data
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
def ultraproduct_pseudometric (x y : ultrafilter_bounded_data 𝒰 X o s) : ℝ := ultrafilter_limit_ennreal 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
private theorem weighted_dist_tendsto (x y : ultrafilter_bounded_data 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (ultraproduct_pseudometric x y)) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine ultrafilter_limit_tendsto_ultrafilter_limit_completeness 𝒰 (C := C + D) ((hC.and hD).mono fun i hi => ?_)
  rw [abs_of_nonneg (by positivity)]
  calc |s i| * dist (x.val i) (y.val i) ≤ |s i| * (dist (x.val i) (o i) + dist (y.val i) (o i)) := by
        gcongr; exact dist_triangle_right _ _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add hi.1 hi.2
theorem weighted_dist_self_eq_zero (x : ultrafilter_bounded_data 𝒰 X o s) : ultraproduct_pseudometric x x = 0 := by simp [ultraproduct_pseudometric]
theorem weighted_dist_comm (x y : ultrafilter_bounded_data 𝒰 X o s) : ultraproduct_pseudometric x y = ultraproduct_pseudometric y x := by simp only [ultraproduct_pseudometric, dist_comm]
theorem weighted_dist_triangle (x y z : ultrafilter_bounded_data 𝒰 X o s) : ultraproduct_pseudometric x z ≤ ultraproduct_pseudometric x y + ultraproduct_pseudometric y z := by
  refine le_of_tendsto_of_tendsto' (weighted_dist_tendsto x z) ((weighted_dist_tendsto x y).add (weighted_dist_tendsto y z)) fun i => ?_
  rw [← mul_add]
  gcongr
  exact dist_triangle _ _ _
end ultrafilter_bounded_data
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : PseudoMetricSpace (ultrafilter_bounded_data 𝒰 X o s) where
  dist x y := ultrafilter_limit_ennreal 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
  dist_self := ultrafilter_bounded_data.weighted_dist_self_eq_zero
  dist_comm := ultrafilter_bounded_data.weighted_dist_comm
  dist_triangle := ultrafilter_bounded_data.weighted_dist_triangle
abbrev ultraproduct_metric_quotient {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) := SeparationQuotient (ultrafilter_bounded_data 𝒰 X o s)
namespace ultraproduct_metric_quotient
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
abbrev mk (x : ultrafilter_bounded_data 𝒰 X o s) : ultraproduct_metric_quotient 𝒰 X o s := SeparationQuotient.mk x
theorem dist_formula_2d (x y : ultrafilter_bounded_data 𝒰 X o s) :
    dist (mk x) (mk y) = ultrafilter_limit_ennreal 𝒰 fun i => |s i| * dist (x.val i) (y.val i) := SeparationQuotient.dist_mk x y
end ultraproduct_metric_quotient

end entropy_decomposition_determinant
