module

public import Proofs.normed_cone_structure_laws
public import Proofs.katet_metric_midpoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace normed_smul_metric_space
theorem cone_isometry_preserves_inner_product {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X] [normed_smul_metric_space X]
    [katet_metric_space X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C) (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E} (ratio_le_sum_cross : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ inner_product_def (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v := by
  have hz : (0 : E) ∈ C := by simpa using hC 0 v ratio_le_sum_cross
  have hn : ∀ u ∈ C, hermitian_norm (f u) = ‖u‖ := fun u hu => by rw [hermitian_norm, ← h0, hf u hu 0 hz, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, inner_product_def (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [inner_product_def, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v ratio_le_sum_cross w hw
  have hb : hermitian_norm (f v ⊞₂ f w) ^ 2 = ‖v + w‖ ^ 2 := by
    rw [norm_add_sq_2, hn v ratio_le_sum_cross, hn w hw, hi v ratio_le_sum_cross w hw, norm_add_sq_real]; ring
  refine ⟨midpoint_eq_of_diam_bound (le_of_sq_le_sq (by rw [hb, hn _ hvw]) (sup_det_nonneg _)) (le_of_eq ?_), hi v ratio_le_sum_cross w hw, fun a => ?_⟩
  · rw [hb, hi _ hvw v ratio_le_sum_cross, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · refine eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [dist_sq_formula_geodesic_square_embedding, gauss_valuation_smul, bregman_smul_right, hn _ (hC a v ratio_le_sum_cross), hn v ratio_le_sum_cross, hi _ (hC a v ratio_le_sum_cross) v ratio_le_sum_cross, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg a.coe_nonneg]
    ring
end normed_smul_metric_space

end entropy_decomposition_determinant
