module
public import Proofs.symplectic_reduction_properties
public import Proofs.generic_smoothness_properties
public import Proofs.kahler_differential_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

def theta_transform_conjecture : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (π : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T → good_finset_gaussian_theta_transformations M (T.map π.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
        ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
          ∀ (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g M),
            theta_series_with_shift_gaussian_theta_transformations_3 M (fractional_linear_transformation γ τ) (A *ᵥ z) (π c) =
              s * ζ c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c

def theta_transform_main_implication_gaussian_theta_transformations_3 : Prop :=
  symplectic_action_well_definedness → theta_spanning_property_gaussian_theta_transformations_2 → theta_span_submodule → nonvanishing_of_period_matrix_gaussian_theta_transformations_2 →
    theta_transform_conjecture

def theta_local_analyticity : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : upper_triangle_indices g → ℂ, ‖t‖ < ε → symmetric_positive_definite_complex_matrix (tau_deformation_by_basis τ t)) ∧
    ∀ c : derivation_rank_kernel_structure g M,
      ContDiffOn ℂ 1 (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) (Metric.ball 0 ε)

def existence_nonvanishing_frame_element_gaussian_theta_transformations_3 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
      ∃ f : Frame g M, extended_frame_determinant M τ f ≠ 0

def symplectic_invariance_nonvanishing : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    (∃ f : Frame g M, extended_frame_determinant M τ f ≠ 0) →
      ∃ f : Frame g M, extended_frame_determinant M (fractional_linear_transformation γ τ) f ≠ 0

def symplectic_invariance_of_nonvanishing_frame : Prop :=
  symplectic_action_well_definedness → theta_transform_conjecture → theta_local_analyticity →
    symplectic_invariance_nonvanishing

def main_result_from_symplectic_hypotheses : Prop :=
  symplectic_action_well_definedness → symplectic_uniform_bound_property → existence_nonvanishing_frame_element_gaussian_theta_transformations_3 →
    symplectic_invariance_nonvanishing → frame_nonvanishing_property_gaussian_theta_transformations_2

def uniform_exponential_decay_bound : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
      (∃ c' : derivation_rank_kernel_structure g M, δ ≤ ‖theta_series_zero_linear_term M τ c'‖) ∧
      (∀ c' : derivation_rank_kernel_structure g M, ‖theta_series_zero_linear_term M τ c'‖ ≤ C) ∧
      ∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T →
        ‖eval (eval_tau_at_c M τ) (product_of_variables_gaussian_theta_transformations T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def closure_membership_from_nonvanishing : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (tau_eigenvalue_span g M),
      (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧ eval x (product_of_variables_gaussian_theta_transformations T) ≠ 0) →
        x ∈ tau_eigenvalue_span g M

def decay_and_closure_from_symplectic_hypotheses : Prop :=
  symplectic_action_well_definedness → symplectic_uniform_bound_property → theta_transform_conjecture → theta_local_analyticity →
    uniform_exponential_decay_bound → closure_membership_from_nonvanishing

def vanishing_ideal_is_prime_for_all_genus_and_level : Prop :=
  ∀ g M : ℕ, (vanishing_ideal_of_tau_set g M).IsPrime

def primality_from_theta_analyticity : Prop :=
  theta_local_analyticity → vanishing_ideal_is_prime_for_all_genus_and_level

def nonzero_polynomial_in_ideal : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (derivation_rank_kernel_structure g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishing_ideal_of_tau_set g M

def main_conclusion_from_ten_hypotheses : Prop :=
  vanishing_ideal_is_prime_for_all_genus_and_level → nonzero_polynomial_in_ideal → frame_nonvanishing_property_gaussian_theta_transformations_2 → theta_local_analyticity →
    closure_membership_from_nonvanishing → generic_smoothness_property → zero_locus_density_property → covering_space_connected →
      local_parametrization_property_gaussian_theta_transformations → zero_locus_covering_property

def level_two_nonvanishing_gaussian_theta_transformations : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∀ z : Fin g → ℂ, ∃ c : derivation_rank_kernel_structure g 2, theta_series_with_shift_gaussian_theta_transformations_3 2 τ z c ≠ 0

def level_two_nonvanishing_implies_divisible_level_nonvanishing : Prop :=
  level_two_nonvanishing_gaussian_theta_transformations → nonvanishing_on_divisible_level

end bounded_height_framework_2.gaussian_theta_transformations
