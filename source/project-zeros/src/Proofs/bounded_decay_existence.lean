module

public import Proofs.prime_sum_integral
public import Proofs.induced_character_orthogonality_2
public import Proofs.bilinear_form_bound_2
public import Proofs.separation_and_integral_estimates

@[expose] public section

namespace spectral_character_approximation

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem analytic_input_data.exists_bounded_function_with_decay (D : analytic_input_data sh) (h0 : ∑ σ : G, D.average_gap 0 σ = 0) {γ : ℝ}
    (hγ : ¬ positive_definite (D.average_gap γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C T1 : ℝ, ∀ T u0 : ℝ, T1 ≤ T → 1 ≤ u0 →
      u0 ≤ T →
      (∀ τ, IntervalIntegrable (target γ ψ u0 T τ) volume 0 T) ∧
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.weighted_integral_sum_dirichlet_series_integral_coefficient_bounds T δ (target γ ψ u0 T) ≤ -(κ * logarithmic_main_term u0 T ^ 2) + C * (logarithmic_main_term u0 T + u0)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.enreal_integral_bound T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * logarithmic_main_term u0 T ^ 2) := by
  obtain ⟨ψ, hψ, kappa_witness, h_nonneg_expression, C0, h_compact_support_exists⟩ := group_convolution_negativity.existence_of_negative_quadratic_bound D h0 hγ
  obtain ⟨C1, h_main_result_2, spectrum_map_comp⟩ := group_convolution_negativity.main_estimate_with_constant D γ hψ
  refine ⟨ψ, hψ, Real.pi * kappa_witness, mul_pos Real.pi_pos h_nonneg_expression, |Real.pi * C0| + C1, 1,
    fun T u0 _ hu0 h_eps_bound => ?_⟩
  have h_eval_ne_zero_2 : 0 < u0 := by linarith
  have valuation_subring_integral : 0 ≤ T := by linarith
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, hS⟩ := spectrum_map_comp T u0 hu0 h_eps_bound
  have hB0 : 0 ≤ logarithmic_main_term u0 T :=
    (Real.log_nonneg one_le_two).trans (group_convolution_negativity.log_two_lower_bound_group_convolution_negativity hu0 h_eps_bound)
  refine ⟨fun τ => ?_, ?_, fun δ hδ hδ1 => ?_⟩
  · have hc : ContinuousOn (fun u : ℝ => u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re))
        (Set.uIcc 0 T) := by
      refine ContinuousOn.mul (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun u hu => ?_) (Continuous.continuousOn (by fun_prop))
      rw [Set.uIcc_of_le valuation_subring_integral] at hu
      exact (show 0 < u0 + u by linarith [hu.1]).ne'
    refine (hc.congr fun u hu => ?_).intervalIntegrable
    rw [Set.uIcc_of_le valuation_subring_integral] at hu
    simp only [target, if_pos (And.intro hu.1 hu.2)]
  · obtain ⟨δ0, h_delta_nonneg_3, hδ⟩ := one_point_weighted_sum_probabilistic_independence_bounds
    refine ⟨δ0, h_delta_nonneg_3, fun δ h1 h2 => (hδ δ h1 h2).trans ?_⟩
    have hp := mul_le_mul_of_nonneg_left (h_compact_support_exists u0 T h_eval_ne_zero_2 valuation_subring_integral) Real.pi_pos.le
    have f1 : Real.pi * C0 * (logarithmic_main_term u0 T + 1) ≤ |Real.pi * C0| * (logarithmic_main_term u0 T + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have f2 : (|Real.pi * C0| + C1) * (logarithmic_main_term u0 T + 1) ≤
        (|Real.pi * C0| + C1) * (logarithmic_main_term u0 T + u0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : Real.pi * (-(kappa_witness * logarithmic_main_term u0 T ^ 2) + C0 * (logarithmic_main_term u0 T + 1)) =
        -(Real.pi * kappa_witness * logarithmic_main_term u0 T ^ 2) + Real.pi * C0 * (logarithmic_main_term u0 T + 1) := by ring
    have e2 : (|Real.pi * C0| + C1) * (logarithmic_main_term u0 T + 1) =
        |Real.pi * C0| * (logarithmic_main_term u0 T + 1) + C1 * (logarithmic_main_term u0 T + 1) := by ring
    linarith
  · refine (hS δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (sq_nonneg _)

end spectral_character_approximation
