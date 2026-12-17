module
public import Proofs.functional_eq_decomposition

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

def automorphic_factorization_existence : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + shifted_vector_gaussian_theta_transformations M Ω m) * H z = G z * H (z + shifted_vector_gaussian_theta_transformations M Ω m)) →
    ∃ (φ : (Fin g ⊕ Fin g → ℤ) → (Fin g → ℂ) → ℂ) (A B : (Fin g → ℂ) → ℂ),
      (∀ m, Differentiable ℂ (φ m)) ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧
      (∃ z, B z ≠ 0) ∧ (∀ m z, B (z + shifted_vector_gaussian_theta_transformations M Ω m) = exp (φ m z) * B z) ∧
      ∀ z, G z * B z = H z * A z

def log_automorphic_factorization : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix Ω →
    ∀ (φ : (Fin g ⊕ Fin g → ℤ) → (Fin g → ℂ) → ℂ) (B : (Fin g → ℂ) → ℂ),
    (∀ m, Differentiable ℂ (φ m)) → Differentiable ℂ B → (∃ z, B z ≠ 0) →
    (∀ m z, B (z + shifted_vector_gaussian_theta_transformations M Ω m) = exp (φ m z) * B z) →
    ∃ (h : (Fin g → ℂ) → ℂ) (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ),
      Differentiable ℂ h ∧
      ∀ m z, exp (h (z + shifted_vector_gaussian_theta_transformations M Ω m)) * B (z + shifted_vector_gaussian_theta_transformations M Ω m) =
        exp (α m + β m ⬝ᵥ z) * (exp (h z) * B z)

def combined_automorphic_implication : Prop :=
  automorphic_factorization_existence → log_automorphic_factorization → functional_equation_decomposition

end bounded_height_framework_2.gaussian_theta_transformations
