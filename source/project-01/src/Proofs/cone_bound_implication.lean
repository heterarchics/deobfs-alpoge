import Proofs.cone_bound_implication_chain
import Proofs.integral_operator_ode
import Proofs.ode_flow_fixed_point
import Proofs.neumann_series_fixed_point
import Proofs.fixed_point_contraction
import Proofs.weighted_derivation_vanishing

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

theorem prop_k_holds_cone_bound_implication_chain : prop_k_cone_bound_implication_chain := by
  intro hC N n C T
  set T₁ : ℝ := |T| + 1 with hT₁
  have t1_pos : 0 < T₁ := by positivity
  obtain ⟨ρ, hρ, X, hX⟩ := ode_fixed_point_lipschitz.fixed_point_existence_and_uniqueness C.field T₁ t1_pos
  have han : ∀ (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ X (y, c) :=
    fun y c hy hc => neumann_series_and_fixed_point.analytic_fixed_point C.field T₁ ρ X hX y c hy hc
  obtain ⟨h_analytic, fderiv_of_smooth_map_differentiable⟩ := fixed_point_path_continuity.fixed_point_path_analytic C.field T₁ ρ hρ X hX han
  set one : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
  set E : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation C.R → complex_vector_main_multivariable_approximation N := fun p l => X p l one with hE
  have h_analytic_at : ∀ (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ E (y, c) := by
    intro y c hy hc
    rw [analyticAt_pi_iff]
    intro l
    exact ((ContinuousMap.evalCLM ℂ one).comp (ContinuousLinearMap.proj l)).analyticAt _ |>.comp (han y c hy hc)
  refine ⟨ρ / 8, by positivity, E, fun y hy => ?_⟩
  have hy₁ : ‖y‖ < T₁ := by rw [hT₁]; linarith [le_abs_self T]
  have h_e_eq_zero : E (y, 0) = y := h_analytic y hy₁
  refine ⟨h_e_eq_zero, fun c => ?_, fun c hc => ?_⟩
  · have h1 := fderiv_of_smooth_map_differentiable y c 0 hy₁ (by simpa using half_pos hρ)
    have h2 : HasDerivAt (fun s : ℂ => E (y, s • c)) (fderiv ℂ E (y, 0) (0, (1 : ℂ) • c)) 0 := by
      have hd : HasFDerivAt E (fderiv ℂ E (y, 0)) (y, 0) :=
        ((h_analytic_at y 0 hy₁ (by simpa using hρ)).differentiableAt).hasFDerivAt
      have hl : HasDerivAt (fun s : ℂ => (y, s • c)) ((0 : complex_vector_main_multivariable_approximation N), (1 : ℂ) • c) 0 :=
        (hasDerivAt_const (0 : ℂ) y).prodMk ((hasDerivAt_id (0 : ℂ)).smul_const c)
      exact hd.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hl (by simp)
    have h3 := h2.unique h1
    simp only [one_smul, zero_smul] at h3
    rw [h3]
    exact congrArg (fun z => eval_polynomial_family C.field z c) (by simpa using h_e_eq_zero)
  · have h_rho_lower_bound : ‖c‖ ≤ ρ / 8 := by simpa using hc
    have hc' : ‖c‖ < ρ := by linarith
    have hg : ∀ t ∈ Metric.ball (0    : ℂ) 3,
        HasDerivAt (fun t : ℂ => E (y, t • c)) (eval_polynomial_family C.field (E (y, t • c)) c) t := by
      intro t ht
      have alternative_bound_from_bundle_holds : ‖t‖ < 3 := by simpa using ht
      have : ‖t • c‖ < ρ / 2 := by
        rw [norm_smul]
        calc ‖t‖ * ‖c‖ ≤ 3 * (ρ / 8) := by
              apply mul_le_mul alternative_bound_from_bundle_holds.le h_rho_lower_bound (norm_nonneg _) (by norm_num)
          _ < ρ / 2 := by linarith
      exact fderiv_of_smooth_map_differentiable y c t hy₁ this
    have hg0 : E (y, (0 : ℂ) • c) = y := by simpa using h_e_eq_zero
    have hg1 : E (y, (1 : ℂ) • c) = E (y, c) := by simp
    refine ⟨h_analytic_at y c hy₁ hc', fun existence_special_eigenvector => ?_, fun opaque_X_property_from_group_data => ?_⟩
    · have := weighted_derivation_and_ode_vanishing.ode_solution_stays_in_pair_variety hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact existence_special_eigenvector)
      rwa [hg1] at this
    · have := weighted_derivation_and_ode_vanishing.ode_solution_stays_in_pair_zero_set hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact opaque_X_property_from_group_data)
      rwa [hg1] at this

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
