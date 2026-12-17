module
public import Proofs.automorphic_factorization

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

def fraction_field_ideal_property : Prop :=
  ∀ (g : ℕ) (G H : (Fin g → ℂ) → ℂ), Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    ∃ A B : (Fin g → ℂ) → ℂ, Differentiable ℂ A ∧ Differentiable ℂ B ∧ (∃ z, B z ≠ 0) ∧
      (∀ z, G z * B z = H z * A z) ∧
      ∀ A' B' : (Fin g → ℂ) → ℂ, Differentiable ℂ A' → Differentiable ℂ B' →
        (∀ z, G z * B' z = H z * A' z) →
          ∃ C : (Fin g → ℂ) → ℂ, Differentiable ℂ C ∧ ∀ z, B' z = C z * B z

def fraction_field_implies_main : Prop :=
  fraction_field_ideal_property → automorphic_factorization_existence

end bounded_height_framework_2.gaussian_theta_transformations
