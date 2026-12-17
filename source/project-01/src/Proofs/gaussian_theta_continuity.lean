module

public import Proofs.period_matrix_continuity
public import Proofs.gaussian_theta_transform_3

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

def local_nonvanishing_property : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ),
    (∃ c, theta_series_zero_linear_term M τ c ≠ 0) → (∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c ≠ 0) →
      ∃ O ∈ nhds (theta_function_gaussian_theta_transformations_2 M τ z₀), ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
        (s r : ℂ), sum_elim_linear_map_gaussian_theta_transformations_3 M τ' z s r ∈ O → s ≠ 0 ∧ r ≠ 0

def continuous_on_nonvanishing_set : Prop :=
  ∀ g M : ℕ, ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
    sum_elim_linear_map_gaussian_theta_transformations_3 M p.1 p.2.1 p.2.2.1 p.2.2.2) {p | symmetric_positive_definite_complex_matrix p.1}

def compact_witness_property : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
      (∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c ≠ 0) →
      ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
        (∀ p ∈ K, symmetric_positive_definite_complex_matrix p.1) ∧ ∃ O ∈ nhds (theta_function_gaussian_theta_transformations_2 M τ z₀),
          ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), symmetric_positive_definite_complex_matrix τ' →
            sum_elim_linear_map_gaussian_theta_transformations_3 M τ' z s r ∈ O →
            ∃ p ∈ K, sum_elim_linear_map_gaussian_theta_transformations_3 M p.1 p.2.1 p.2.2.1 p.2.2.2 = sum_elim_linear_map_gaussian_theta_transformations_3 M τ' z s r

def approximation_near_reference_property : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
      (∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c ≠ 0) →
      ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, symmetric_positive_definite_complex_matrix p.1 →
        sum_elim_linear_map_gaussian_theta_transformations_3 M p.1 p.2.1 p.2.2.1 p.2.2.2 = theta_function_gaussian_theta_transformations_2 M τ z₀ →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, symmetric_positive_definite_complex_matrix q.1 →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), symmetric_positive_definite_complex_matrix τ'' ∧
            sum_elim_linear_map_gaussian_theta_transformations_3 M τ'' z' s' r' = sum_elim_linear_map_gaussian_theta_transformations_3 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def condition_a_implies_continuity : Prop :=
  continuous_on_nonvanishing_set → compact_witness_property → approximation_near_reference_property →
    period_matrix_continuity

def condition_c_implies_theta_proportionality : Prop :=
  symplectic_uniform_bound_property → existence_of_zprime_for_related_matrices → theta_proportional_implies_lattice_shift → period_matrix_continuity

end bounded_height_framework_2.gaussian_theta_transformations
