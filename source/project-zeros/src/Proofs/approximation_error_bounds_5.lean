module

public import Proofs.weighted_grid_sum_defs
public import Proofs.piecewise_integral_average
public import Proofs.approximation_integral_error
public import Proofs.essential_variation_bounds_2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem approximation_error_bounds_bump_function_integral_bounds {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (h_ne_zero_right : 0 < Δ) (abs_disc_ge_one : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    Measurable (fun u => piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) ∧
      (∀ u, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤ 4) ∧
      ∫ u in (0 : ℝ)..T, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤
        8 * (1 + |γ|) * Δ * (1 + logarithmic_main_term u0 T) ∧
      BoundedVariationOn (fun u => piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 T) ∧
      (eVariationOn (fun u => piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 T)).toReal ≤ 20 * (1 + |γ|) * (1 + logarithmic_main_term u0 T) := by
  have hT : 0 ≤ T := le_trans (by positivity) hRT
  have h_eval_ne_zero_2 : 0 < u0 := by linarith
  have hM : 0 ≤ logarithmic_main_term u0 T :=
    mul_nonneg h_eval_ne_zero_2.le (Real.log_nonneg (by have := div_nonneg hT h_eval_ne_zero_2.le; linarith))
  have hV := approximation_variation_error.approximation_error_variation_bound (γ := γ) hψ hu0 h_ne_zero_right abs_disc_ge_one hRT hTR τ
  refine ⟨(house_bound_transfer.auxiliary_function_measurable γ ψ u0 T Δ R τ).sub
      (house_bound_transfer.target_function_measurable γ ψ u0 T τ), fun u => ?_,
    approximation_integral_error.approximation_error_bound_approximation_integral_error (γ := γ) hψ hu0 h_ne_zero_right abs_disc_ge_one hRT hTR τ,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hV⟩
  obtain ⟨h1, h2⟩ := house_bound_transfer.piecewise_bounded_by_two (γ := γ) hψ h_eval_ne_zero_2 T h_ne_zero_right R τ u
  obtain ⟨h3, -, h4⟩ := house_bound_transfer.target_function_bounds (γ := γ) hψ h_eval_ne_zero_2 T τ u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem target_function_properties {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T : ℝ} (hu0 : 0 < u0)
    (hT : 0 ≤ T) (τ : G) :
    Measurable (target γ ψ u0 T τ) ∧
      (∀ u, 0 ≤ target γ ψ u0 T τ u ∧ target γ ψ u0 T τ u ≤ 2 * (u0 / (u0 + max u 0))) ∧
      (∀ u, u ∉ Set.Icc 0 T → target γ ψ u0 T τ u = 0) ∧
      ∫ u in (0 : ℝ)..T, target γ ψ u0 T τ u ≤ 2 * logarithmic_main_term u0 T := by
  refine ⟨house_bound_transfer.target_function_measurable γ ψ u0 T τ, fun u => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := house_bound_transfer.target_function_bounds (γ := γ) hψ hu0 T τ u
    exact ⟨h1, h2⟩
  · unfold target
    exact if_neg hu
  · have hcont : ContinuousOn (fun u : ℝ => 2 * (u0 / (u0 + u))) (Set.uIcc 0 T) := by
      intro u hu
      rw [Set.uIcc_of_le hT] at hu
      have : u0 + u ≠ 0 := by linarith [hu.1]
      fun_prop (disch := assumption)
    have hmono : (∫ u in (0 : ℝ)..T, target γ ψ u0 T τ u) ≤
        ∫ u in (0 : ℝ)..T, 2 * (u0 / (u0 + u)) :=
      intervalIntegral.integral_mono_on hT
        (house_bound_transfer.target_function_interval_integrable (γ := γ) hψ hu0 T τ 0 T) hcont.intervalIntegrable
        fun u hu => by
          have := (house_bound_transfer.target_function_bounds (γ := γ) hψ hu0 T τ u).2.1
          rwa [max_eq_left hu.1] at this
    have h_nondeg_jacobian_lift : ∫ u in (0 : ℝ)..T, 2 * (u0 / (u0 + u)) = 2 * logarithmic_main_term u0 T := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) u0, add_zero,
        integral_inv_of_pos hu0 (by linarith)]
      unfold logarithmic_main_term
      congr 2
      field_simp
    linarith

end spectral_character_approximation.bump_function_integral_bounds
