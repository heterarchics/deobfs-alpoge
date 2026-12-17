module
public import Proofs.galois_degree_discriminant_bound
public import Proofs.period_matrix_continuity
public import Proofs.theta_series_nonvanishing_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

open MvPolynomial

variable {g M : ℕ}

def monic_polynomial_vanishing_property (g M D : ℕ) : Prop :=
  ∀ I : Option (Fin g) → derivation_rank_kernel_structure g M,
    ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℚ), q.Monic ∧
      (∀ (k : ℕ) (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ),
        ((q.coeff k).coeff m).den ∣ D) ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), symmetric_positive_definite_complex_matrix τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * theta_series_zero_linear_term M τ c)
            (fun c => (t : ℂ) * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) *
            (extended_jacobian_determinant M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def level_divisibility_with_annihilation (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → monic_polynomial_annihilation_property_gaussian_theta_transformations g M

def level_denominator_property (L : ℕ → ℕ) (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    0 < D g M ∧ monic_polynomial_vanishing_property g M (D g M)

def level_norm_with_period_integral_bound (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → 0 < N g M ∧ period_integral_bound g M hM (N g M)

def denominator_implies_weighted_annihilator : Prop :=
  ∀ g M D : ℕ, 0 < D → monic_polynomial_vanishing_property g M D → weighted_homogeneous_annihilator_condition g M D

def level_property_invariant_scaling (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → invariant_scaling_equality g M

def level_property_continuity_on_domain (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → continuity_on_domain g M

def level_property_nonvanishing_polynomial_existence (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → nonvanishing_polynomial_existence_height_discriminant_degree_bounds g M

def level_property_bounded_coefficient_polynomial_existence (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → bounded_coefficient_polynomial_existence g M

def level_property_ring_coefficient_polynomial_existence (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → ring_coefficient_polynomial_existence g M

def main_implication_chain_conjecture : Prop :=
  rational_function_representation_conjecture → denominator_clearing_conjecture_gaussian_theta_transformations → ideal_primality_conjecture → nonvanishing_of_sigma_function_gaussian_theta_transformations_3 →
    extended_ideal_properties → locus_density_conjecture → nonvanishing_on_divisible_level →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → monic_polynomial_annihilation_property_gaussian_theta_transformations g M → invariant_scaling_equality g M →
      continuity_on_domain g M → nonvanishing_polynomial_existence_height_discriminant_degree_bounds g M →
        bounded_coefficient_polynomial_existence g M

def secondary_implication_conjecture : Prop :=
  local_smoothness_prop → ∀ g M : ℕ, 0 < M → invariant_scaling_equality g M → zero_locus_membership_height_discriminant_degree_bounds g M →
    approximation_near_reference g M → continuity_on_domain g M

end bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds
