module
public import Proofs.symplectic_theta_conjecture

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

variable {g : ℕ}

def extended_jacobian_determinant (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) : ℂ :=
  (Matrix.of fun s t : Option (Fin g) =>
    t.elim (theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I s)) fun j =>
      fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (I s)) z (Pi.single j 1)).det

def parametric_solution_set (g M : ℕ) : Set (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ ∧ ∃ (z : Fin g → ℂ) (s r : ℂ),
    x = Sum.elim (s • eval_tau_at_c M τ) (r • fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)}

def vanishing_ideal_gaussian_theta_transformations_2 (g M : ℕ) : Ideal (MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :=
  vanishingIdeal ℂ (parametric_solution_set g M)

def zero_locus_membership_prop : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M),
      (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧
        eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) →
      (∃ c : derivation_rank_kernel_structure g M, x (Sum.inr c) ≠ 0) → x ∈ parametric_solution_set g M

def local_smoothness_prop : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : upper_triangle_indices g → ℂ, ‖t‖ < ε → symmetric_positive_definite_complex_matrix (tau_deformation_by_basis τ t)) ∧
    ∀ c : derivation_rank_kernel_structure g M,
      ContDiffOn ℂ 1 (fun p : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) =>
        theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ p.1) p.2 c) (Metric.ball 0 ε ×ˢ Set.univ)

def nonvanishing_jacobian_prop : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → derivation_rank_kernel_structure g M, extended_jacobian_determinant M τ z I ≠ 0

def divisibility_nonvanishing_prop : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → derivation_rank_kernel_structure g M, extended_jacobian_determinant M τ z I ≠ 0

def main_implication_1_gaussian_theta_transformations : Prop :=
  symplectic_action_well_definedness → symplectic_uniform_bound_property → theta_transform_conjecture → local_smoothness_prop →
    nonvanishing_jacobian_prop → divisibility_nonvanishing_prop

def closure_membership_prop : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (parametric_solution_set g M),
      (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧
        eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) →
      (∃ c : derivation_rank_kernel_structure g M, x (Sum.inr c) ≠ 0) → x ∈ parametric_solution_set g M

def main_implication_2_gaussian_theta_transformations : Prop :=
  symplectic_action_well_definedness → symplectic_uniform_bound_property → theta_transform_conjecture → local_smoothness_prop →
    uniform_exponential_decay_bound → level_two_nonvanishing_gaussian_theta_transformations → closure_membership_prop

def ideal_primality_prop : Prop :=
  ∀ g M : ℕ, (vanishing_ideal_gaussian_theta_transformations_2 g M).IsPrime

def smoothness_implies_primality : Prop :=
  local_smoothness_prop → ideal_primality_prop

def ideal_generation_prop : Prop :=
  ∀ (g M : ℕ)
    (q : Fin (g * (g + 1) / 2 + g + 3) → MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + g + 3)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishing_ideal_gaussian_theta_transformations_2 g M

def main_implication_3_gaussian_theta_transformations : Prop :=
  ideal_primality_prop → ideal_generation_prop → frame_nonvanishing_property_gaussian_theta_transformations_2 →
    divisibility_nonvanishing_prop → theta_local_analyticity → local_smoothness_prop → closure_membership_prop →
      generic_smoothness_property → zero_locus_density_property → covering_space_connected →
        local_parametrization_property_gaussian_theta_transformations → zero_locus_membership_prop

end bounded_height_framework_2.gaussian_theta_transformations
