module

public import Mathlib

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant

private def step_indicator_diff_orthogonal_pair_lattice_steps (s b : ℝ) : ℝ := (if b ≤ s then 1 else 0) - if b < 0 then 1 else 0

private theorem step_indicator_diff_as_Ioc_indicators (s : ℝ) : step_indicator_diff_orthogonal_pair_lattice_steps s = fun b => (Icc 0 s).indicator 1 b - (Ioo s 0).indicator 1 b := by
  funext b
  simp only [step_indicator_diff_orthogonal_pair_lattice_steps, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem abs_step_indicator_diff (s b : ℝ) : |step_indicator_diff_orthogonal_pair_lattice_steps s b| = (Icc 0 s).indicator 1 b + (Ioo s 0).indicator 1 b := by
  simp only [step_indicator_diff_orthogonal_pair_lattice_steps, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem interval_indicator_integrable_entropy_decomposition_determinant (a b : ℝ) : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

private theorem integrable_indicator_open_interval (a b : ℝ) : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo

private theorem step_indicator_diff_integral_eq_s (s : ℝ) : ∫ b, step_indicator_diff_orthogonal_pair_lattice_steps s b = s := by
  rw [step_indicator_diff_as_Ioc_indicators, integral_sub (interval_indicator_integrable_entropy_decomposition_determinant _ _) (integrable_indicator_open_interval _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem abs_step_indicator_diff_integral (s : ℝ) : ∫ b, |step_indicator_diff_orthogonal_pair_lattice_steps s b| = |s| := by
  simp only [abs_step_indicator_diff]
  rw [integral_add (interval_indicator_integrable_entropy_decomposition_determinant _ _) (integrable_indicator_open_interval _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integrable_prod_x (hX : Measurable X) (int : Integrable X μ) :
    Integrable (fun q : Ω × ℝ => step_indicator_diff_orthogonal_pair_lattice_steps (X q.1) q.2) (μ.prod volume) := by
  have lp_element_measurable : Measurable fun q : Ω × ℝ => step_indicator_diff_orthogonal_pair_lattice_steps (X q.1) q.2 := by
    refine Measurable.sub ?_ ?_
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff lp_element_measurable.aestronglyMeasurable).2 ⟨.of_forall fun ω => ?_, ?_⟩
  · simp only [step_indicator_diff_as_Ioc_indicators]
    exact (interval_indicator_integrable_entropy_decomposition_determinant _ _).sub (integrable_indicator_open_interval _ _)
  · simpa only [Real.norm_eq_abs, abs_step_indicator_diff_integral] using int.abs

private theorem measure_superlevel_set_integral_formula (hX : Measurable X) (b : ℝ) :
    μ.real {ω | b ≤ X ω} - (if b < 0 then 1 else 0) = ∫ ω, step_indicator_diff_orthogonal_pair_lattice_steps (X ω) b ∂μ := by
  have hm : MeasurableSet {ω | b ≤ X ω} := measurableSet_le measurable_const hX
  have e : (fun ω => if b ≤ X ω then (1 : ℝ) else 0) = {ω | b ≤ X ω}.indicator 1 := by
    funext ω
    simp [indicator]
  simp only [step_indicator_diff_orthogonal_pair_lattice_steps]
  rw [integral_sub (e ▸ (integrable_const 1).indicator hm) (integrable_const _), e, integral_indicator_one hm,
    integral_const, probReal_univ, one_smul]

theorem integrable_superlevel_set_measure (hX : Measurable X) (int : Integrable X μ) :
    Integrable fun b => μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0 := by
  simp only [measure_superlevel_set_integral_formula hX]
  exact (integrable_prod_x hX int).integral_prod_right

theorem integral_superlevel_set_eq_integral_X (hX : Measurable X) (int : Integrable X μ) :
    ∫ b, (μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0) = ∫ ω, X ω ∂μ := by
  simp only [measure_superlevel_set_integral_formula hX]
  rw [← integral_integral_swap (integrable_prod_x hX int)]
  simp only [step_indicator_diff_integral_eq_s]

end entropy_decomposition_determinant
