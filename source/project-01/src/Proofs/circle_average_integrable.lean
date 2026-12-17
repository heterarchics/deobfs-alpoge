import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_estimates.circle_average_integrability

theorem circle_integrable_from_continuous_on (g : ℂ → ℂ → ℝ) (s : ℝ)
    (hg : ContinuousOn (fun p : ℂ × ℂ => g p.1 p.2) (sphere 0 |s| ×ˢ sphere 0 1)) :
    CircleIntegrable (fun z => Real.circleAverage (fun t => g t z) 0 s) 0 1 := by
  have hc : Continuous (fun p : ℝ × ℝ => (circleMap 0 s p.2, circleMap 0 1 p.1)) := by
    fun_prop
  have hG : Continuous (fun p : ℝ × ℝ => g (circleMap 0 s p.2) (circleMap 0 1 p.1)) :=
    hg.comp_continuous hc fun p => ⟨circleMap_mem_sphere' 0 s p.2, by simp⟩
  have opaque_X_property_from_group_data : Continuous fun φ : ℝ => ∫ θ in (0 : ℝ)..2 * Real.pi,
      g (circleMap 0 s θ) (circleMap 0 1 φ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun φ θ => g (circleMap 0 s θ) (circleMap 0 1 φ)) hG _ _
  rw [circleIntegrable_def]
  simp only [Real.circleAverage_def]
  exact (opaque_X_property_from_group_data.const_smul ((2 * Real.pi)⁻¹ : ℝ)).intervalIntegrable _ _

end bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_estimates.circle_average_integrability
