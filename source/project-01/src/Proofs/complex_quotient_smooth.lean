import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation

open Complex Set Filter Topology

noncomputable def isomorphic_extension_criterion (g s : ℂ → ℂ) (z : ℂ) : ℂ :=
  if s z = 0 then deriv g z / deriv s z else g z / s z

theorem quotient_nonzero_case {g s : ℂ → ℂ} {z : ℂ} (h : s z ≠ 0) : isomorphic_extension_criterion g s z = g z / s z := by
  simp [isomorphic_extension_criterion, h]

theorem quotient_zero_case {g s : ℂ → ℂ} {z : ℂ} (h : s z = 0) :
    isomorphic_extension_criterion g s z = deriv g z / deriv s z := by
  simp [isomorphic_extension_criterion, h]

theorem quotient_times_denominator {g s : ℂ → ℂ} {z : ℂ} (hg : s z = 0 → g z = 0) : s z * isomorphic_extension_criterion g s z = g z := by
  by_cases h : s z = 0
  · simp [h, hg h]
  · rw [quotient_nonzero_case h]; field_simp

theorem quotient_differentiable_at_dirichlet_kernel_approximation {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U) {z : ℂ} (hz : z ∈ U)
    (house_zero_eq_zero_house_function_and_theta_polynomials : s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableAt ℂ (isomorphic_extension_criterion g s) z := by
  have h_mem_nhds_3 : U ∈ 𝓝 z := hU.mem_nhds hz
  by_cases h0 : s z = 0
  · obtain ⟨h_cond, hds⟩ := house_zero_eq_zero_house_function_and_theta_polynomials h0
    have dg : DifferentiableOn ℂ (dslope g z) U := (Complex.differentiableOn_dslope h_mem_nhds_3).2 hg
    have snd_equivariant_maps_and_constructible_functions_2 : DifferentiableOn ℂ (dslope s z) U := (Complex.differentiableOn_dslope h_mem_nhds_3).2 hs
    have h_dslope_ne_zero : dslope s z z ≠ 0 := by rw [dslope_same]; exact hds
    have hcont : ContinuousAt (dslope s z) z := (snd_equivariant_maps_and_constructible_functions_2.differentiableAt h_mem_nhds_3).continuousAt
    have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ w in 𝓝 z, dslope s z w ≠ 0 := hcont.eventually_ne h_dslope_ne_zero
    have heq : isomorphic_extension_criterion g s =ᶠ[𝓝 z] fun w => dslope g z w / dslope s z w := by
      filter_upwards [aeval_homogeneous_scaling_independence_valuation] with w hw
      by_cases hwz : w = z
      · subst hwz; rw [quotient_zero_case h0, dslope_same, dslope_same]
      · have diff_nonzero : w - z ≠ 0 := sub_ne_zero.2 hwz
        have theta_series_eq : s w ≠ 0 := by
          intro theta_series_eq; apply hw
          rw [dslope_of_ne _ hwz, slope_def_module, theta_series_eq, h0]; simp
        rw [quotient_nonzero_case theta_series_eq, dslope_of_ne _ hwz, dslope_of_ne _ hwz, slope_def_module,
          slope_def_module, h_cond, h0]
        simp only [sub_zero, smul_eq_mul]
        field_simp
    exact ((dg.differentiableAt h_mem_nhds_3).div (snd_equivariant_maps_and_constructible_functions_2.differentiableAt h_mem_nhds_3) h_dslope_ne_zero).congr_of_eventuallyEq heq
  · have hcont : ContinuousAt s z := (hs.differentiableAt h_mem_nhds_3).continuousAt
    have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hcont.eventually_ne h0
    have heq : isomorphic_extension_criterion g s =ᶠ[𝓝 z] fun w => g w / s w := by
      filter_upwards [aeval_homogeneous_scaling_independence_valuation] with w hw; rw [quotient_nonzero_case hw]
    exact ((hg.differentiableAt h_mem_nhds_3).div (hs.differentiableAt h_mem_nhds_3) h0).congr_of_eventuallyEq heq

theorem quotient_differentiable_on {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableOn ℂ (isomorphic_extension_criterion g s) U :=
  fun z hz => (quotient_differentiable_at_dirichlet_kernel_approximation hU hg hs hz (house_zero_eq_zero_house_function_and_theta_polynomials z hz)).differentiableWithinAt

theorem quotient_continuous_on {g s : ℂ → ℂ} {U F : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (squared_polynomial_bound : ContinuousOn g F) (aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : Continuous s)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ F, z ∉ U → s z ≠ 0) : ContinuousOn (isomorphic_extension_criterion g s) F := by
  intro z hz
  by_cases h_mem_u : z ∈ U
  · exact (quotient_differentiable_at_dirichlet_kernel_approximation hU hg hs h_mem_u (house_zero_eq_zero_house_function_and_theta_polynomials z h_mem_u)).continuousAt.continuousWithinAt
  · have h0 := hout z hz h_mem_u
    have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ w in 𝓝 z, s w ≠ 0 := aeval_homogeneous_scalar_mul_polynomial_kernel_quotient.continuousAt.eventually_ne h0
    have heq : isomorphic_extension_criterion g s =ᶠ[𝓝[F] z] fun w => g w / s w := by
      filter_upwards [nhdsWithin_le_nhds aeval_homogeneous_scaling_independence_valuation] with w hw; rw [quotient_nonzero_case hw]
    exact ((squared_polynomial_bound z hz).div aeval_homogeneous_scalar_mul_polynomial_kernel_quotient.continuousAt.continuousWithinAt h0).congr_of_eventuallyEq heq
      (quotient_nonzero_case h0)

theorem quotient_diff_cont_on_cl {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : Differentiable ℂ s)
    (squared_polynomial_bound : ContinuousOn g (closure U))
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ closure U, z ∉ U → s z ≠ 0) : DiffContOnCl ℂ (isomorphic_extension_criterion g s) U :=
  ⟨quotient_differentiable_on hU hg hs.differentiableOn house_zero_eq_zero_house_function_and_theta_polynomials,
    quotient_continuous_on hU hg hs.differentiableOn squared_polynomial_bound hs.continuous house_zero_eq_zero_house_function_and_theta_polynomials hout⟩

end elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation
