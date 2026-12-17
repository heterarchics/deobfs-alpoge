module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals

def step_indicator_diff_orthogonal_pair_lattice_steps (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem step_indicator_diff_as_Ioc_indicators (s : ℝ) : step_indicator_diff_orthogonal_pair_lattice_steps s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [step_indicator_diff_orthogonal_pair_lattice_steps, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem abs_step_indicator_diff (s a : ℝ) : |step_indicator_diff_orthogonal_pair_lattice_steps s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [step_indicator_diff_orthogonal_pair_lattice_steps, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem Ioc_indicator_integrable (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem Ioc_indicator_integral (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

theorem integrable_prod_x (s : ℝ) : Integrable (step_indicator_diff_orthogonal_pair_lattice_steps s) := by
  rw [step_indicator_diff_as_Ioc_indicators]; exact (Ioc_indicator_integrable _ _).sub (Ioc_indicator_integrable _ _)

theorem step_indicator_diff_integral_eq_s (s : ℝ) : ∫ a, step_indicator_diff_orthogonal_pair_lattice_steps s a = s := by
  rw [step_indicator_diff_as_Ioc_indicators, integral_sub (Ioc_indicator_integrable _ _) (Ioc_indicator_integrable _ _), Ioc_indicator_integral, Ioc_indicator_integral, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem abs_step_indicator_diff_integral (s : ℝ) : ∫ a, |step_indicator_diff_orthogonal_pair_lattice_steps s a| = |s| := by
  simp only [abs_step_indicator_diff]
  rw [integral_add (Ioc_indicator_integrable _ _) (Ioc_indicator_integrable _ _), Ioc_indicator_integral, Ioc_indicator_integral, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

section Weighted
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {f g : Ω → ℝ}

omit [SFinite μ] in
private theorem prod_integrable_step_indicator_diff (hf : Measurable f) (hg : Measurable g) (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable (fun q : Ω × ℝ => g q.1 * step_indicator_diff_orthogonal_pair_lattice_steps (f q.1) q.2) (μ.prod volume) := by
  have lp_element_measurable : Measurable fun q : Ω × ℝ => g q.1 * step_indicator_diff_orthogonal_pair_lattice_steps (f q.1) q.2 := by
    refine Measurable.mul (by fun_prop) (Measurable.sub ?_ ?_)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff lp_element_measurable.aestronglyMeasurable).2
    ⟨.of_forall fun ω => (integrable_prod_x (f ω)).const_mul (g ω), ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, abs_step_indicator_diff_integral]
  simpa only [abs_mul] using int.abs

omit [SFinite μ] in
private theorem step_integral_representation_orthogonal_pair_lattice_steps (hf : Measurable f) (hg : Integrable g μ) (a : ℝ) :
    (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - (if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω * step_indicator_diff_orthogonal_pair_lattice_steps (f ω) a ∂μ := by
  have int : Integrable (fun ω => g ω * (if a ≤ f ω then 1 else 0)) μ :=
    (hg.indicator (measurableSet_le (f := fun _ => a) measurable_const hf)).congr
      (.of_forall fun p => by simp [indicator])
  split_ifs with h
  · rw [← integral_sub int hg]
    exact integral_congr_ae (.of_forall fun p => by simp [step_indicator_diff_orthogonal_pair_lattice_steps, h, mul_sub])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [step_indicator_diff_orthogonal_pair_lattice_steps, h])

theorem step_difference_integrable_orthogonal_pair_lattice_steps_2 (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable fun a => (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0 := by
  simp only [step_integral_representation_orthogonal_pair_lattice_steps hf hg']
  exact (prod_integrable_step_indicator_diff hf hg int).integral_prod_right

theorem conditional_integral_equals_product (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    ∫ a, ((∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω * f ω ∂μ := by
  simp only [step_integral_representation_orthogonal_pair_lattice_steps hf hg']
  rw [← integral_integral_swap (prod_integrable_step_indicator_diff hf hg int)]
  simp only [integral_const_mul, step_indicator_diff_integral_eq_s]
end Weighted

theorem integral_split_at_zero {u : ℝ → ℝ} {t : ℝ} (int : Integrable fun a => u a - if a ≤ 0 then t else 0) :
    (∫ a in Ioi (0 : ℝ), u a) + ∫ a in Iic (0 : ℝ), (u a - t) = ∫ a, (u a - if a ≤ 0 then t else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
