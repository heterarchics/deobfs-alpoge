module
public import Proofs.gaussian_theta_transformations_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def theta_lattice_sum (N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (r : Fin g → ℤ) : ℂ :=
  ∑' ℓ : Fin g → ℤ, let x : Fin g → ℂ := fun j => ((r j + N * ℓ j : ℤ) : ℂ)
    exp (Real.pi * I / N * (x ⬝ᵥ Ω *ᵥ x))

def theta_uniqueness_conjecture : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix Ω →
    ∀ (e : ℕ) (α : Fin g → Fin (M ^ 2)) (u : (Fin g → Fin (e + 2)) → ℂ),
      (∀ b : Fin g → Fin ((e + 1) * M ^ 2), ∑ k, u k *
        theta_lattice_sum ((e + 1) * (e + 2) * M ^ 2) Ω (fun j => ((e : ℤ) + 1) *
          ((α j : ℤ) + (M : ℤ) ^ 2 * (k j : ℤ)) - ((e : ℤ) + 2) * (b j : ℤ)) = 0) →
      u = 0

def theta_implies_main : Prop :=
  theta_uniqueness_conjecture → orthogonality_prop

end bounded_height_framework_2.gaussian_theta_transformations
