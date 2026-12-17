module
public import Proofs.theta_function_lattice_sum

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def norm_scaling_conjecture : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (μ : ℝ) (e : Equiv.Perm (derivation_rank_kernel_structure g M))
      (e' : Equiv.Perm (derivation_rank_kernel_structure g 2)), positive_definite_imaginary_bound c τ' ∧ 0 < μ ∧
      (∀ a s, quadrant_condition a s → quadrant_condition (e a) (e' s)) ∧
      (∀ a, ‖theta_series_zero_linear_term M τ a‖ = μ * ‖theta_series_zero_linear_term M τ' (e a)‖) ∧
      ∀ f : Frame g M, ‖extended_frame_determinant M τ f‖ = μ ^ dimension_formula_g g * ‖extended_frame_determinant M τ' (e ∘ f)‖

def polynomial_integral_dependence (g M : ℕ) : Prop :=
  ∀ (T : ℕ) (P : MvPolynomial (derivation_rank_kernel_structure g M) ℚ),
    P.IsHomogeneous (dimension_formula_g g * T) →
    (∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ‖MvPolynomial.aeval (theta_series_zero_linear_term M τ) P‖ ≤ C * ‖extended_frame_determinant M τ‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
        MvPolynomial.aeval (theta_series_zero_linear_term M τ) P ^ m + ∑ j ∈ Finset.range m,
          MvPolynomial.aeval (extended_frame_determinant M τ) (Q (m - j)) * MvPolynomial.aeval (theta_series_zero_linear_term M τ) P ^ j = 0

def polynomial_dependence_eventually : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → polynomial_integral_dependence g M

end bounded_height_framework_2.gaussian_theta_transformations
