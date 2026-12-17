module
public import Proofs.theta_multiplier_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def symplectic_sign_mod4 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : ℂ :=
  if ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 then 1 else -1

def generating_symplectic_forms (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 (2 • B) 0 1) ∨
    (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 0 (2 • B) 1) ∨
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ congruent_identity_mod_n 2 U ∧
      γ = fromBlocks U 0 0 (U⁻¹)ᵀ

def symplectic_generated_by_forms_gaussian_theta_transformations_2 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    congruent_identity_mod_n 2 γ → γ ∈ Submonoid.closure {δ | generating_symplectic_forms δ}

def metaplectic_lift_existence_gaussian_theta_transformations_2 : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ ∧ ∃ s : ℂ,
      theta_transformation_property_gaussian_theta_transformations_3 (fromBlocks 1 (2 • B) 0 1) τ s ∧
        s ^ 2 = (denominator_block (fromBlocks 1 (2 • B) 0 1) τ).det

def symmetric_matrix_periodicity_property : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ ∧ ∃ s : ℂ,
      theta_transformation_property_gaussian_theta_transformations_3 (fromBlocks 1 0 (2 • B) 1) τ s ∧
        s ^ 2 = (denominator_block (fromBlocks 1 0 (2 • B) 1) τ).det

def unit_determinant_periodicity_property : Prop :=
  ∀ (g : ℕ) (U : Matrix (Fin g) (Fin g) ℤ), IsUnit U.det → congruent_identity_mod_n 2 U →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ ∧ ∃ s : ℂ,
      theta_transformation_property_gaussian_theta_transformations_3 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ s ∧
        s ^ 2 = (U.det : ℂ) * (denominator_block (fromBlocks U 0 0 (U⁻¹)ᵀ) τ).det

def modular_forms_implication_gaussian_theta_transformations_2 : Prop :=
  level_two_theta_multiplier → theta_multiplier_cocycle → symplectic_generated_by_forms_gaussian_theta_transformations_2 →
    metaplectic_lift_existence_gaussian_theta_transformations_2 → symmetric_matrix_periodicity_property →
      unit_determinant_periodicity_property → existence_theta_multiplier_determinant_gaussian_theta_transformations_3

end bounded_height_framework_2.gaussian_theta_transformations

