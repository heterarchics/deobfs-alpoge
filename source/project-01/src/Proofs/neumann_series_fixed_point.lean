import Proofs.integral_operator_ode

noncomputable section

open Filter Topology Metric
open scoped ContDiff NNReal

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.neumann_series_and_fixed_point

variable {N R : ℕ}

private theorem neumann_series_invertibility {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : ‖A‖ < 1) : (1 - A).IsInvertible := by
  obtain ⟨u, hu⟩ := IsUnit.one_sub_of_norm_lt_one hA
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) ?_ ?_
  · rw [← hu]; exact u.mul_inv
  · rw [← hu]; exact u.inv_mul

theorem analytic_fixed_point (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (T ρ : ℝ)
    (X : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R → (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)))
    (hX : ∀ (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R), ‖y‖ < T → ‖c‖ < ρ →
      integral_operator_and_ode_map.integral_ode_map F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → integral_operator_and_ode_map.integral_ode_map F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (integral_operator_and_ode_map.integral_ode_map F (y, c)) (Metric.ball 0 (T + 1)))
    (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R) (hy : ‖y‖ < T) (hc : ‖c‖ < ρ) : AnalyticAt ℂ X (y, c) := by
  obtain ⟨hfix, hlt, -, hlip⟩ := hX y c hy hc
  set x₀ := X (y, c)
  let f : (complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) × (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)) → Fin N → C(Set.Icc (0 : ℝ) 1, ℂ) :=
    fun q => q.2 - integral_operator_and_ode_map.integral_ode_map F q.1 q.2
  have hf : ContDiffAt ℂ ω f ((y, c), x₀) :=
    (analyticAt_snd.sub (integral_operator_and_ode_map.integral_ode_map_analytic F ((y, c), x₀))).contDiffAt
  have hP : DifferentiableAt ℂ (integral_operator_and_ode_map.integral_ode_map F (y, c)) x₀ :=
    ((integral_operator_and_ode_map.integral_ode_map_analytic F ((y, c), x₀)).comp
      (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun x => ((y, c), x)) x₀)).differentiableAt
  have h₁ : HasFDerivAt (fun x => f ((y, c), x))
      (fderiv ℂ f ((y, c), x₀) ∘L ContinuousLinearMap.inr ℂ (complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) _) x₀ :=
    (hf.differentiableAt (by simp)).hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right (y, c) x₀)
  have h₂ : HasFDerivAt (fun x => f ((y, c), x)) (1 - fderiv ℂ (integral_operator_and_ode_map.integral_ode_map F (y, c)) x₀) x₀ :=
    (hasFDerivAt_id x₀).sub hP.hasFDerivAt
  have hnorm : ‖fderiv ℂ (integral_operator_and_ode_map.integral_ode_map F (y, c)) x₀‖ < 1 := by
    have := norm_fderiv_le_of_lipschitzOn ℂ (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)) hlip
    refine this.trans_lt ?_
    norm_num
  have hinv : (fderiv ℂ f ((y, c), x₀) ∘L ContinuousLinearMap.inr ℂ (complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) _).IsInvertible := by
    rw [h₁.unique h₂]; exact neumann_series_invertibility _ hnorm
  have sum_of_coefficients : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hψ := hf.contDiffAt_implicitFunction sum_of_coefficients hinv
  have homogeneous_component_id := hf.implicitFunction_apply_self sum_of_coefficients hinv
  have aeval_homogeneous_scaling_independence_valuation := hf.eventually_apply_implicitFunction sum_of_coefficients hinv
  have rational_in_zmultiples_implies_zero : f ((y, c), x₀) = 0 := sub_eq_zero.2 hfix.symm
  simp only [rational_in_zmultiples_implies_zero] at aeval_homogeneous_scaling_independence_valuation
  have hball : ∀ᶠ p in 𝓝 (y, c), hf.implicitFunction sum_of_coefficients hinv p ∈ ball (0 : Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)) (T + 1) :=
    hψ.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by rw [homogeneous_component_id]; exact mem_ball_zero_iff.2 hlt))
  have hy' : ∀ᶠ p in 𝓝 (y, c), ‖p.1‖ < T ∧ ‖p.2‖ < ρ :=
    ((continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hy).and
      ((continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const hc)
  have heq : hf.implicitFunction sum_of_coefficients hinv =ᶠ[𝓝 (y, c)] X := by
    filter_upwards [aeval_homogeneous_scaling_independence_valuation, hball, hy'] with p hp hb ⟨h1, h2⟩
    obtain ⟨-, -, huniq, -⟩ := hX p.1 p.2 h1 h2
    exact huniq _ (mem_ball_zero_iff.1 hb).le (sub_eq_zero.1 hp).symm
  exact hψ.analyticAt.congr heq

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.neumann_series_and_fixed_point
