module
public import Proofs.fixed_submodule_decomposition
public import Proofs.vojta_integral_functional
public import Proofs.matrix_map_height_identities

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace step_function_variation_bound
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem step_bound_product (y : h.W.M.F) (hy : h.finite_step_range_condition y) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hyR : step_function_threshold_probabilistic_independence_bounds y R) (total_coeff_degree : ∀ a, -h.normalized_degree (y.step a) ≤ c) : h.conductor_sum y ≤ 2 * R * c := by
  have hf : MeasureTheory.Integrable fun a => h.normalized_degree (y.step a) := h.valid_implies_integrable_step hy
  have key : ∀ a, -h.normalized_degree (y.step a) ≤ (Set.Icc (-R) R).indicator (fun _ => c) a := by
    intro a
    by_cases ha : a ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ha]
      exact total_coeff_degree a
    · rw [Set.indicator_of_notMem ha]
      rcases not_and_or.mp ha with h1 | h1
      · push_neg at h1
        have htop : y.step a = ⊤ := top_unique (by rw [← hyR.1]; exact y.anti h1.le)
        rw [htop, h.height_top_submodule_zero]
        simp
      · push_neg at h1
        rw [hyR.2 a h1, h.height_bot_submodule_zero]
        simp
  have hint : MeasureTheory.Integrable ((Set.Icc (-R) R).indicator (fun _ => c)) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).2
      (MeasureTheory.integrableOn_const (by simp))
  unfold conductor_sum
  rw [← MeasureTheory.integral_neg]
  calc ∫ a, -h.normalized_degree (y.step a) ≤ ∫ a, (Set.Icc (-R) R).indicator (fun _ => c) a :=
        MeasureTheory.integral_mono hf.neg hint key
    _ = 2 * R * c := by
        rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc]
        simp only [Real.volume_real_Icc_of_le (by linarith : -R ≤ R), smul_eq_mul]
        ring

end step_function_variation_bound

end additive_combinatorics_sieve.Field
