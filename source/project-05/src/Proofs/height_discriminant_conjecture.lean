import Proofs.theta_series_modular_deriv

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations

open NumberField Height Module

def height_bound_conjecture_gaussian_theta_transformations_3 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, height_bound_siegel_lemma τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : shift_pair g M → L),
      finrank ℚ L = d → proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
        2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C

lemma discriminant_log_nonneg_valuation_height_bounds_5 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero L)
  have : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
  rw [← this]
  exact_mod_cast h

end bounded_height_framework.gaussian_theta_transformations

end
