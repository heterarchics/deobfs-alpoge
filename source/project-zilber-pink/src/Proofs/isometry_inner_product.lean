module

public import Proofs.normed_cone_structure
public import Proofs.pi_lp2_metric_midpoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace normed_smul_metric_space
theorem isometry_preserves_inner_product {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]
    [normed_smul_metric_space X]
    [katet_metric_space X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C)
      (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E}
      (boolean_component_weight : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ fin_sum_inclusion (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v :=
  by
  have h_log_nonneg_15 : (0 : E) ∈ C := by simpa using hC 0 v boolean_component_weight
  have hn : ∀ u ∈ C, p_adic_norm_formula (f u) = ‖u‖ := fun u hu => by
    rw [p_adic_norm_formula, ← h0, hf u hu 0 h_log_nonneg_15, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, fin_sum_inclusion (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [fin_sum_inclusion, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v boolean_component_weight w hw
  refine ⟨?_, hi v boolean_component_weight w hw, fun a => ?_⟩
  · have hs : p_adic_norm_formula (f v ⊞₂ f w) = p_adic_norm_formula (f (v + w)) := by
      have hb := norm_sq_expansion (f v) (f w)
      rw [hn v boolean_component_weight, hn w hw, hi v boolean_component_weight w hw] at hb
      rw [hn _ hvw, ← sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg _), hb, norm_add_sq_real]; ring
    refine op_characterization hs.ge (le_of_eq ?_)
    rw [hs, hn _ hvw, hi _ hvw v boolean_component_weight, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · have ha := hC a v boolean_component_weight
    have he := op_characterization (w := f ((a : ℝ) • v)) (x := a • f v) (y := 0) ?_ ?_
    · rwa [op_zero_right] at he
    · rw [op_zero_right, hn _ ha, norm_smul_nnreal, hn v boolean_component_weight, norm_smul, NNReal.norm_eq]
    · rw [op_zero_right, inner_zero_right_normed_cone_structure_3, add_zero, norm_smul_nnreal, inner_smul_right_normed_cone_structure, hi _ ha v boolean_component_weight, hn v boolean_component_weight,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact le_of_eq (by ring)
end normed_smul_metric_space

end entropy_decomposition_determinant
