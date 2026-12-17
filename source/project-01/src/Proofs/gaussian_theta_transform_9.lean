module

public import Proofs.gaussian_theta_transformations_13

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

def def_gaussian_theta_transformations_2 (g M : ℕ) : Prop :=
  0 < M → ∀ (I : Option (Fin g) → derivation_rank_kernel_structure g M) (b : derivation_rank_kernel_structure g M),
    ∃ (ι : Type) (ℓ : ι → (MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ ×
        MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) →ₗ[ℂ] ℂ),
      (∀ i m, ℓ i (monomial m 1, 0) ∈ cyclotomic_subfield M ∧
        ℓ i (0, monomial m 1) ∈ cyclotomic_subfield M) ∧
      ∀ A B, functional_equation_condition M I b A B ↔ ∀ i, ℓ i (A, B) = 0

def def_gaussian_theta_transformations_3 : Prop :=
  ∀ g M : ℕ, summability_and_hassum_property g M → integrality_and_symmetry_property g M → rational_matrix_uniqueness g →
    def_gaussian_theta_transformations_2 g M

end bounded_height_framework_2.gaussian_theta_transformations
