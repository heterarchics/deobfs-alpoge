module

public import Proofs.ultrafilter_limit_selection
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
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  {o : ∀ i, X i} {s : I → ℝ}
def ultraproduct_pseudometric (x y : ultrafilter_bounded_data 𝒰 X o s) : ℝ := ultrafilter_limit_ennreal 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
private theorem tendsto_weighted_dist (x y : ultrafilter_bounded_data 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (ultraproduct_pseudometric x y)) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine tendsto_to_supremum 𝒰 (C := C + D) ?_
  filter_upwards [hC, hD] with i h1 h2
  rw [abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (dist_triangle_right (x.val i) (y.val i) (o i))
    (abs_nonneg (s i))]
theorem dist_self_eq_zero_ultraproduct_pseudometric (x : ultrafilter_bounded_data 𝒰 X o s) : ultraproduct_pseudometric x x = 0 := by
  simp [ultraproduct_pseudometric]
theorem dist_symm_ultraproduct_pseudometric (x y : ultrafilter_bounded_data 𝒰 X o s) : ultraproduct_pseudometric x y = ultraproduct_pseudometric y x := by
  simp only [ultraproduct_pseudometric, dist_comm]
theorem dist_triangle_ineq (x y z : ultrafilter_bounded_data 𝒰 X o s) : ultraproduct_pseudometric x z ≤ ultraproduct_pseudometric x y + ultraproduct_pseudometric y z := by
  refine le_of_tendsto_of_tendsto' (tendsto_weighted_dist x z)
    ((tendsto_weighted_dist x y).add (tendsto_weighted_dist y z)) fun i => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (abs_nonneg _)
end ultrafilter_bounded_data
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : PseudoMetricSpace (ultrafilter_bounded_data 𝒰 X o s) where
  dist x y := ultrafilter_limit_ennreal 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
  dist_self := ultrafilter_bounded_data.dist_self_eq_zero_ultraproduct_pseudometric
  dist_comm := ultrafilter_bounded_data.dist_symm_ultraproduct_pseudometric
  dist_triangle := ultrafilter_bounded_data.dist_triangle_ineq
abbrev ultraproduct_metric_quotient {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) := SeparationQuotient (ultrafilter_bounded_data 𝒰 X o s)
namespace ultraproduct_metric_quotient
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
abbrev mk (x : ultrafilter_bounded_data 𝒰 X o s) : ultraproduct_metric_quotient 𝒰 X o s := SeparationQuotient.mk x
theorem dist_2d_points (x y : ultrafilter_bounded_data 𝒰 X o s) :
    dist (mk x) (mk y) = ultrafilter_limit_ennreal 𝒰 fun i => |s i| * dist (x.val i) (y.val i) := by
  exact SeparationQuotient.dist_mk x y
end ultraproduct_metric_quotient

end entropy_decomposition_determinant
