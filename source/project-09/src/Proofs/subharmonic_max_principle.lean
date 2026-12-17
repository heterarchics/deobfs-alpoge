import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.maximum_principle_subharmonic_2

private lemma second_fderiv_nonneg_at_local_min_maximum_principle_subharmonic {v : ℂ → ℝ} {z : ℂ} (boolean_component_weight : ContDiffAt ℝ 2 v z) (exists_orthogonal_nilpotent_element : IsLocalMin v z)
    (w : ℂ) : 0 ≤ fderiv ℝ (fderiv ℝ v) z w w := by
  set φ : ℝ → ℝ := fun t => v (z + t • w)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 v y := boolean_component_weight.eventually (by simp)
  have hlc : Continuous (fun t : ℝ => z + t • w) := by fun_prop
  have has_deriv_at_smul_single : Tendsto (fun t : ℝ => z + t • w) (𝓝 0) (𝓝 z) := by
    simpa using hlc.tendsto 0
  have h_linear_map_2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z + s • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add z
  have h_mapped_poly_degree : deriv φ =ᶠ[𝓝 0] fun t => fderiv ℝ v (z + t • w) w := by
    filter_upwards [has_deriv_at_smul_single.eventually homogeneous_form_eval_diophantine_approximation_main_2] with t ht
    have hd : DifferentiableAt ℝ v (z + t • w) := ht.differentiableAt (by norm_num)
    exact (hd.hasFDerivAt.comp_hasDerivAt t (h_linear_map_2 t)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (boolean_component_weight.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have modular_difference_expression_derivative : HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • w) w) (fderiv ℝ (fderiv ℝ v) z w w) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) (z + (0 : ℝ) • w) := by
      simpa using hfd.hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • w)) (fderiv ℝ (fderiv ℝ v) z w) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) h1 (h_linear_map_2 0)
    have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) w)
    simpa using h4
  have hφ2 : deriv (deriv φ) 0 = fderiv ℝ (fderiv ℝ v) z w w := by
    rw [h_mapped_poly_degree.deriv_eq]; exact modular_difference_expression_derivative.deriv
  by_contra hneg
  push Not at hneg
  have hφ1 : deriv φ 0 = 0 := by
    rw [h_mapped_poly_degree.eq_of_nhds]; simp [exists_orthogonal_nilpotent_element.fderiv_eq_zero]
  have hcont : ContinuousAt φ 0 := by
    have : ContinuousAt v (z + (0 : ℝ) • w) := by simpa using boolean_component_weight.continuousAt
    exact ContinuousAt.comp (g := v) (f := fun t : ℝ => z + t • w) (x := (0 : ℝ)) this hlc.continuousAt
  have hmax : IsLocalMax φ 0 := isLocalMax_of_deriv_deriv_neg (by rw [hφ2]; exact hneg) hφ1 hcont
  have h_local_min : IsLocalMin φ 0 := by
    have hm : IsLocalMin v (z + (0 : ℝ) • w) := by simpa using exists_orthogonal_nilpotent_element
    exact IsLocalMin.comp_continuous (g := fun t : ℝ => z + t • w) (b := (0 : ℝ)) hm hlc.continuousAt
  have hconst : ∀ᶠ t in 𝓝 (0 : ℝ), φ t = φ 0 := by
    filter_upwards [hmax, h_local_min] with t h1 h2 using le_antisymm h1 h2
  have moller_character_formula : deriv φ =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [hconst.eventually_nhds] with t ht
    have : φ =ᶠ[𝓝 t] fun _ => φ 0 := ht
    rw [this.deriv_eq]; simp
  have : deriv (deriv φ) 0 = 0 := by rw [moller_character_formula.deriv_eq]; simp
  linarith

theorem maximum_principle_subharmonic {v : ℂ → ℝ} {r : ℝ} (boolean_component_weight : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 v z)
    (hc : ContinuousOn v (closedBall 0 r)) (hneg : ∀ z ∈ ball (0 : ℂ) r, complex_hessian_quadratic_form_main_multivariable_approximation v z 1 < 0)
    (hb : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ v z) : ∀ z ∈ closedBall (0 : ℂ) r, 0 ≤ v z := by
  intro z hz
  by_contra hlt
  push Not at hlt
  obtain ⟨z₀, hz₀, exists_orthogonal_nilpotent_element⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMinOn ⟨z, hz⟩ hc
  have cons_le_sum_pairs : v z₀ < 0 := lt_of_le_of_lt (exists_orthogonal_nilpotent_element hz) hlt
  have h_in_ball : z₀ ∈ ball (0 : ℂ) r := by
    rcases (mem_closedBall.1 hz₀).lt_or_eq with h | h
    · exact mem_ball.2 h
    · exact absurd (hb z₀ (mem_sphere.2 h)) (not_le.2 cons_le_sum_pairs)
  have hloc : IsLocalMin v z₀ :=
    exists_orthogonal_nilpotent_element.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds h_in_ball) ball_subset_closedBall)
  have h1 := second_fderiv_nonneg_at_local_min_maximum_principle_subharmonic (boolean_component_weight z₀ h_in_ball) hloc 1
  have h2 := second_fderiv_nonneg_at_local_min_maximum_principle_subharmonic (boolean_component_weight z₀ h_in_ball) hloc (I • 1)
  have h3 := hneg z₀ h_in_ball
  unfold complex_hessian_quadratic_form_main_multivariable_approximation at h3
  linarith

end bounded_height_framework.main_multivariable_approximation.maximum_principle_subharmonic_2
