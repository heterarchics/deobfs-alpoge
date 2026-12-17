module
public import Proofs.deformation_gaussian_theta

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

def period_matrix_continuity : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
      (∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c ≠ 0) →
      ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (theta_function_gaussian_theta_transformations_2 M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), symmetric_positive_definite_complex_matrix τ' →
          sum_elim_linear_map_gaussian_theta_transformations_3 M τ' z s r ∈ O →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), symmetric_positive_definite_complex_matrix τ'' ∧
            sum_elim_linear_map_gaussian_theta_transformations_3 M τ'' z' s' r' = sum_elim_linear_map_gaussian_theta_transformations_3 M τ' z s r ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def period_continuity_implication : Prop :=
  zero_locus_membership_prop → nonvanishing_on_divisible_level → period_matrix_continuity → deformation_surjectivity_statement

end bounded_height_framework_2.gaussian_theta_transformations
