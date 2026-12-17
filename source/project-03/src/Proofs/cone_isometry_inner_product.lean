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
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E} (boolean_component_weight : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ inner_product_form (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v := by
  have hz : (0 : E) ∈ C := by simpa using hC 0 v boolean_component_weight
  have hn : ∀ u ∈ C, norm_from_origin (f u) = ‖u‖ := fun u hu => by rw [norm_from_origin, ← h0, hf u hu 0 hz, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, inner_product_form (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [inner_product_form, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v boolean_component_weight w hw
  have hb : norm_from_origin (f v ⊞₂ f w) ^ 2 = ‖v + w‖ ^ 2 := by
    rw [norm_add_sq_x, hn v boolean_component_weight, hn w hw, hi v boolean_component_weight w hw, norm_add_sq_real]; ring
  refine ⟨midpoint_eq_of_diam_bound (le_of_sq_le_sq (by rw [hb, hn _ hvw]) (norm_nonneg_normed_cone_structure_2 _)) (le_of_eq ?_), hi v boolean_component_weight w hw, fun a => ?_⟩
  · rw [hb, hi _ hvw v boolean_component_weight, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · refine eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [dist_sq_formula_geodesic_square_embedding, norm_smul_normed_cone_structure, bregman_smul_right, hn _ (hC a v boolean_component_weight), hn v boolean_component_weight, hi _ (hC a v boolean_component_weight) v boolean_component_weight, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg a.coe_nonneg]
    ring
end normed_smul_metric_space

end entropy_decomposition_determinant
