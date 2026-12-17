module
public import Proofs.invariant_conjecture_locus
public import Proofs.gaussian_theta_transform_3

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix

def symplectic_theta_determinant_condition_gaussian_theta_transformations_3 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      congruent_identity_mod_n M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) (A *ᵥ z) c = h z * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) →
            h 0 ^ 2 * A.det = 1

end bounded_height_framework_2.gaussian_theta_transformations
