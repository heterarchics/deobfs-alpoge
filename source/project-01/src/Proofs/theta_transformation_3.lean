module
public import Proofs.functional_eq_decomposition

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix MvPolynomial Complex

variable {g : ℕ}

def theta_constant_property : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ), F (z + shifted_vector_gaussian_theta_transformations M Ω m) = F z) →
    ∃ c : ℂ, ∀ z, F z = c

def theta_transformation_property_gaussian_theta_transformations_5 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + shifted_vector_gaussian_theta_transformations M Ω m) = exponential_multiplier M Ω 1 m z * F z) →
    ∃ a : derivation_rank_kernel_structure g M → ℂ, ∀ z, F z = ∑ c, a c * theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c

def theta_factorization_property : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix Ω →
    ∀ (e : ℕ) (F : (Fin g → ℂ) → ℂ), Differentiable ℂ F →
    (∀ m z, F (z + shifted_vector_gaussian_theta_transformations M Ω m) = exponential_multiplier M Ω (e + 2) m z * F z) →
    ∃ (n : ℕ) (A B : Fin n → (Fin g → ℂ) → ℂ), (∀ i, Differentiable ℂ (A i)) ∧
      (∀ i, Differentiable ℂ (B i)) ∧
      (∀ i m z, A i (z + shifted_vector_gaussian_theta_transformations M Ω m) = exponential_multiplier M Ω 1 m z * A i z) ∧
      (∀ i m z, B i (z + shifted_vector_gaussian_theta_transformations M Ω m) = exponential_multiplier M Ω (e + 1) m z * B i z) ∧
      ∀ z, F z = ∑ i, A i z * B i z

def theta_properties_to_homogeneous_representation : Prop :=
  theta_constant_property → theta_transformation_property_gaussian_theta_transformations_5 → theta_factorization_property → homogeneous_polynomial_representation_gaussian_theta_transformations

end bounded_height_framework_2.gaussian_theta_transformations
