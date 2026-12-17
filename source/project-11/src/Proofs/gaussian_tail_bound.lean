module

public import Proofs.size_index_type_instances

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
namespace entropy_decomposition_determinant

theorem tail_bound_nonneg (d ϑ : ℝ) : 0 ≤ gaussian_truncated_expectation d ϑ :=
  integral_nonneg fun _ => le_max_right _ _

theorem tail_bound_by_gaussian_mgf (d ϑ : ℝ) :
    gaussian_truncated_expectation d ϑ ≤ (∫ z, Real.exp (d * z) ∂gaussianReal 0 1) * Real.exp (-ϑ) := by
  rw [gaussian_truncated_expectation, ← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    ((integrable_exp_mul_gaussianReal d).mul_const _) (.of_forall fun z => ?_)
  refine max_le ?_ (by positivity)
  simp only [← Real.exp_add, ← sub_eq_add_neg]
  linarith [Real.add_one_le_exp (d * z - ϑ)]

theorem tail_bound_tends_to_zero (d : ℝ) : Tendsto (gaussian_truncated_expectation d) atTop (𝓝 0) := by
  refine squeeze_zero (tail_bound_nonneg d) (tail_bound_by_gaussian_mgf d) ?_
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (∫ z, Real.exp (d * z) ∂gaussianReal 0 1)

theorem integrable_on_positive_reals_by_domination {g : ℝ → ℝ} (anti : Antitone g) (h₀ : ∀ r, 0 ≤ g r) {d : ℝ}
    (h : ∀ r, g r ≤ gaussian_truncated_expectation d r) : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul (∫ z, Real.exp (d * z) ∂gaussianReal 0 1))
    anti.measurable.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (h₀ r)]
  exact (h r).trans (tail_bound_by_gaussian_mgf d r)

end entropy_decomposition_determinant
