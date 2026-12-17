module
public import Proofs.theta_transformation_determinant
public import Proofs.theta_series_shift

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

def symplectic_theta_transformation_property : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → congruent_identity_mod_n K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ z : Fin g → ℂ,
        theta_series_sum_gaussian_theta_transformations_2 (numerator_block γ τ) 0 0 ((denominator_block γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
          (denominator_block γ τ).det *
            exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
              (denominator_block γ τ)⁻¹ᵀ) *ᵥ z)) *
            theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z ^ 2

end bounded_height_framework_2.gaussian_theta_transformations

