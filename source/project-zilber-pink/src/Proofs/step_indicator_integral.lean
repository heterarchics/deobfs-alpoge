module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals

def predicate_monotone_in_radius_v2 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem eq_G_minus (s : ℝ) :
    predicate_monotone_in_radius_v2 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  rcases le_or_gt a s with h1 | h1 <;> rcases le_or_gt a 0 with h2 | h2 <;>
    simp [predicate_monotone_in_radius_v2, h1, h2, not_lt_of_ge, not_le_of_gt]

private theorem abs_sign_function_value (s a : ℝ) :
    |predicate_monotone_in_radius_v2 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  rcases le_or_gt a s with h1 | h1 <;> rcases le_or_gt a 0 with h2 | h2 <;>
    simp [predicate_monotone_in_radius_v2, h1, h2, not_lt_of_ge, not_le_of_gt]

private theorem indicator_Ioc_integrable (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 (continuous_one.integrableOn_Ioc)

private theorem integral_interval_indicator (a b : ℝ) :
    ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

theorem integrable_sign_function (s : ℝ) : Integrable (predicate_monotone_in_radius_v2 s) := by
  rw [eq_G_minus]
  exact (indicator_Ioc_integrable 0 s).sub (indicator_Ioc_integrable s 0)

theorem integral_eq_s (s : ℝ) : ∫ a, predicate_monotone_in_radius_v2 s a = s := by
  rw [eq_G_minus, integral_sub (indicator_Ioc_integrable 0 s) (indicator_Ioc_integrable s 0), integral_interval_indicator, integral_interval_indicator]
  rcases le_total s 0 with h | h <;> simp [h]

private theorem integral_abs_eq_abs_s (s : ℝ) : ∫ a, |predicate_monotone_in_radius_v2 s a| = |s| := by
  simp_rw [abs_sign_function_value]
  rw [integral_add (indicator_Ioc_integrable 0 s) (indicator_Ioc_integrable s 0), integral_interval_indicator, integral_interval_indicator]
  rcases le_total s 0 with h | h <;> simp [h, abs_of_nonpos, abs_of_nonneg]

section Weighted
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {f g : Ω → ℝ}

omit [SFinite μ] in
private theorem integrable_product_sign_function (hf : Measurable f) (hg : Measurable g)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable (fun q : Ω × ℝ => g q.1 * predicate_monotone_in_radius_v2 (f q.1) q.2) (μ.prod volume) := by
  have hc : Measurable fun q : Ω × ℝ => predicate_monotone_in_radius_v2 (f q.1) q.2 :=
    (Measurable.ite (measurableSet_le measurable_snd (hf.comp measurable_fst)) measurable_const
      measurable_const).sub
      (Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
        measurable_const)
  rw [integrable_prod_iff (show Measurable (fun q : Ω × ℝ => g q.1 * predicate_monotone_in_radius_v2 (f q.1) q.2) from
    (hg.comp measurable_fst).mul hc).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun ω => (integrable_sign_function (f ω)).const_mul (g ω), ?_⟩
  refine int.norm.congr (Eventually.of_forall fun ω => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_const_mul, integral_abs_eq_abs_s]

omit [SFinite μ] in
private theorem inner_product_integral_step_formula (hf : Measurable f) (hg : Integrable g μ) (a : ℝ) :
    (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - (if a ≤ 0 then ∫ ω, g ω ∂μ else 0) =
      ∫ ω, g ω * predicate_monotone_in_radius_v2 (f ω) a ∂μ := by
  have hi : Integrable (fun ω => g ω * (if a ≤ f ω then 1 else 0)) μ :=
    (hg.indicator (measurableSet_le (measurable_const : Measurable fun _ : Ω => a) hf)).congr
      (Eventually.of_forall fun ω => by simp [indicator_apply])
  by_cases h : a ≤ 0
  · simp only [predicate_monotone_in_radius_v2, h, ite_true, mul_sub, mul_one]
    rw [integral_sub hi hg]
  · simp [predicate_monotone_in_radius_v2, h]

theorem inner_product_step_integrable (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable fun a =>
      (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0 := by
  simp_rw [inner_product_integral_step_formula hf hg']
  exact (integrable_product_sign_function hf hg int).integral_prod_right

theorem integral_step_function_equals_integral_gf (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    ∫ a, ((∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) =
      ∫ ω, g ω * f ω ∂μ := by
  simp_rw [inner_product_integral_step_formula hf hg']
  rw [← integral_integral_swap (integrable_product_sign_function hf hg int)]
  simp only [integral_const_mul, integral_eq_s]
end Weighted

theorem split_integral_with_threshold {u : ℝ → ℝ} {t : ℝ}
    (int : Integrable fun a => u a - if a ≤ 0 then t else 0) :
    (∫ a in Ioi (0 : ℝ), u a) + ∫ a in Iic (0 : ℝ), (u a - t) =
      ∫ a, (u a - if a ≤ 0 then t else 0) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [not_le.2 (mem_Ioi.1 ha)]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
