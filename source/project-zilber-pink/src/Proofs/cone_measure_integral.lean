module
public import Proofs.cone_partition_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.field_data
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime]

theorem p_adic_measure_is_finite : IsFiniteMeasure (inverse_measure_on_Ico p) := by
  constructor
  unfold inverse_measure_on_Ico
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]

theorem bounded_measurable_integrable_cone {f : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) :
    Integrable (fun μ => (f μ : ℝ)) (inverse_measure_on_Ico p) := by
  haveI := p_adic_measure_is_finite (p := p)
  obtain ⟨B, hB⟩ := hfb
  refine Integrable.mono' (integrable_const (B : ℝ)) hf.coe_nnreal_real.aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => ?_)
  simpa using hB μ

theorem product_bounded_integrable_cone {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    Integrable (fun μ => (f μ * g μ : ℝ)) (inverse_measure_on_Ico p) := by
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have h := bounded_measurable_integrable_cone (p := p) (hf.mul hg) ⟨A * B, fun μ => mul_le_mul' (hA μ) (hB μ)⟩
  simpa only [Pi.mul_apply, NNReal.coe_mul] using h

theorem cone_integral_linear_combination {κ : Type} (s : Finset κ) (w : κ → ℝ≥0) {h f : ℝ → ℝ≥0} {g : κ → ℝ → ℝ≥0}
    (hh : Measurable h) (h_bounded_poly : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : ∀ q ∈ s, Measurable (g q)) (hgb : ∀ q ∈ s, ∃ B : ℝ≥0, ∀ μ, g q μ ≤ B) :
    inner_product_module_map_teichmuller p h (f + ∑ q ∈ s, w q • g q) = inner_product_module_map_teichmuller p h f + ∑ q ∈ s, (w q : ℝ) * inner_product_module_map_teichmuller p h (g q) := by
  have hi : ∀ q ∈ s, Integrable (fun μ => (w q : ℝ) * ((h μ : ℝ) * (g q μ : ℝ))) (inverse_measure_on_Ico p) :=
    fun q hq => (product_bounded_integrable_cone hh h_bounded_poly (hg q hq) (hgb q hq)).const_mul _
  have e : inner_product_module_map_teichmuller p h (f + ∑ q ∈ s, w q • g q) =
      ∫ μ, ((h μ : ℝ) * (f μ : ℝ) + ∑ q ∈ s, (w q : ℝ) * ((h μ : ℝ) * (g q μ : ℝ))) ∂inverse_measure_on_Ico p := by
    unfold inner_product_module_map_teichmuller
    congr 1
    funext μ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_sum,
      NNReal.coe_mul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e, integral_add (product_bounded_integrable_cone hh h_bounded_poly hf hfb) (integrable_finset_sum s hi),
    integral_finset_sum s hi]
  congr 1
  exact Finset.sum_congr rfl fun q _ => integral_const_mul _ _

theorem cone_integral_cauchy_schwarz {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : inner_product_module_map_teichmuller p f g ≤ √(inner_product_module_map_teichmuller p f f) * √(inner_product_module_map_teichmuller p g g) := by
  haveI := p_adic_measure_is_finite (p := p)
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have auxiliary_complex_matrix_G_result : MemLp (fun μ => (f μ : ℝ)) (ENNReal.ofReal 2) (inverse_measure_on_Ico p) :=
    MemLp.of_bound hf.coe_nnreal_real.aestronglyMeasurable (A : ℝ)
      (ae_of_all _ fun μ => by simpa [Real.norm_eq_abs] using hA μ)
  have entropy_bound_m : MemLp (fun μ => (g μ : ℝ)) (ENNReal.ofReal 2) (inverse_measure_on_Ico p) :=
    MemLp.of_bound hg.coe_nnreal_real.aestronglyMeasurable (B : ℝ)
      (ae_of_all _ fun μ => by simpa [Real.norm_eq_abs] using hB μ)
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun μ => NNReal.coe_nonneg (f μ)) (ae_of_all _ fun μ => NNReal.coe_nonneg (g μ)) auxiliary_complex_matrix_G_result entropy_bound_m
  have e : ∀ γ : ℝ → ℝ≥0, (∫ μ, (γ μ : ℝ) ^ (2 : ℝ) ∂inverse_measure_on_Ico p) ^ (1 / (2 : ℝ)) = √(inner_product_module_map_teichmuller p γ γ) := by
    intro γ
    rw [Real.sqrt_eq_rpow]
    congr 1
    unfold inner_product_module_map_teichmuller
    congr 1
    funext μ
    rw [Real.rpow_two, _root_.sq]
  rw [e f, e g] at key
  exact key

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.field_data
