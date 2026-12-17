module
public import Proofs.symplectic_theta_identity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def theta_transformation_property_gaussian_theta_transformations_3 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) : Prop :=
  ∀ z : Fin g → ℂ,
    theta_series_sum_gaussian_theta_transformations_2 (numerator_block γ τ) 0 0 ((denominator_block γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
          (denominator_block γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z

def uniform_bounded_theta_multiplier : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → congruent_identity_mod_n K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ s : ℂ, theta_transformation_property_gaussian_theta_transformations_3 γ τ s →
        s ^ 2 = (denominator_block γ τ).det

def level_two_theta_multiplier : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ ∈ symplecticGroup (Fin g) ℤ → congruent_identity_mod_n 2 γ → ∃ c : ℂ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ s : ℂ, theta_transformation_property_gaussian_theta_transformations_3 γ τ s →
        s ^ 2 = c * (denominator_block γ τ).det

def existence_theta_multiplier_determinant_gaussian_theta_transformations_3 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → congruent_identity_mod_n K γ →
      ∃ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ ∧ ∃ s : ℂ, theta_transformation_property_gaussian_theta_transformations_3 γ τ s ∧
        s ^ 2 = (denominator_block γ τ).det

def theta_multiplier_cocycle : Prop :=
  ∀ (g : ℕ) (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ₁ ∈ symplecticGroup (Fin g) ℤ → γ₂ ∈ symplecticGroup (Fin g) ℤ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ s₁ s₂ : ℂ,
        theta_transformation_property_gaussian_theta_transformations_3 γ₁ (numerator_block γ₂ τ) s₁ → theta_transformation_property_gaussian_theta_transformations_3 γ₂ τ s₂ →
          theta_transformation_property_gaussian_theta_transformations_3 (γ₁ * γ₂) τ (s₁ * s₂)

def implication_chain_theta : Prop :=
  level_two_theta_multiplier → existence_theta_multiplier_determinant_gaussian_theta_transformations_3 → uniform_bounded_theta_multiplier

end bounded_height_framework_2.gaussian_theta_transformations

