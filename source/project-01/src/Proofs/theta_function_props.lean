module
public import Proofs.theta_transformation_3

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def theta_function_sum (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) (a : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' ℓ : Fin g → ℤ, let u : Fin g → ℂ := fun j => (M : ℂ) * ℓ j + (a j : ℂ) / (k * M)
    exp (Real.pi * I * k * (u ⬝ᵥ Ω *ᵥ u) + 2 * Real.pi * I * k * (u ⬝ᵥ z))

def theta_differentiability_and_functional_eq : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix Ω →
    ∀ (k : ℕ), 0 < k → ∀ a : Fin g → ℤ, Differentiable ℂ (theta_function_sum M Ω k a) ∧
      ∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
        theta_function_sum M Ω k a (z + shifted_vector_gaussian_theta_transformations M Ω m) =
          exponential_multiplier M Ω k m z * theta_function_sum M Ω k a z

def theta_spanning_property_gaussian_theta_transformations_3 : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix Ω →
    ∀ (k : ℕ), 0 < k → ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + shifted_vector_gaussian_theta_transformations M Ω m) = exponential_multiplier M Ω k m z * F z) →
    ∃ c : (Fin g → Fin (k * M ^ 2)) → ℂ,
      ∀ z, F z = ∑ a, c a * theta_function_sum M Ω k (fun j => (a j : ℤ)) z

def theta_product_decomposition_gaussian_theta_transformations : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix Ω →
    ∀ (e : ℕ) (c : Fin g → ℤ),
    ∃ coeff : (Fin g → Fin (M ^ 2)) → (Fin g → Fin ((e + 1) * M ^ 2)) → ℂ, ∀ z,
      theta_function_sum M Ω (e + 2) c z = ∑ a, ∑ b, coeff a b *
        (theta_function_sum M Ω 1 (fun j => (a j : ℤ)) z *
          theta_function_sum M Ω (e + 1) (fun j => (b j : ℤ)) z)

def theta_main_implication : Prop :=
  theta_differentiability_and_functional_eq → theta_spanning_property_gaussian_theta_transformations_3 → theta_product_decomposition_gaussian_theta_transformations →
    theta_factorization_property

end bounded_height_framework_2.gaussian_theta_transformations
