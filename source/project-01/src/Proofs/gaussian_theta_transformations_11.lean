module
public import Proofs.gaussian_theta_transformations_9

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix

def congruence_condition_gaussian_theta_transformations : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      γ ∈ symplecticGroup (Fin g) ℤ → congruent_identity_mod_n (M * N) γ → symmetric_positive_definite_complex_matrix τ →
        theta_proportional_gaussian_theta_transformations_2 M τ (numerator_block γ τ) → level_M_symplectic_condition M γ

def conditional_congruence : Prop :=
  theta_transformation_under_symplectic → theta_constant_nonvanishing_reduction → congruence_condition_gaussian_theta_transformations

def symplectic_action_faithful : Prop :=
  ∀ g : ℕ, ∃ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ ∧
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      numerator_block γ τ = τ → γ = 1 ∨ γ = -1

def identity_fixes_period_matrix : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), numerator_block 1 τ = τ

def theta_function_differentiable_gaussian_theta_transformations : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M), symmetric_positive_definite_complex_matrix τ →
    Differentiable ℂ fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c

def quasi_periodicity_implies_exp_form_gaussian_theta_transformations_3 : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : (Fin g → ℂ) → ℂ), 0 < K → symmetric_positive_definite_complex_matrix τ →
    Differentiable ℂ κ → (∀ z, κ z ≠ 0) →
    (∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (K : ℂ) • shift_vector τ p q) = Complex.exp (a ⬝ᵥ z + c) * κ z) →
    ∃ (Q : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ z = Complex.exp (z ⬝ᵥ Q *ᵥ z + a ⬝ᵥ z + c)

def functional_equation_theta_ratio : Prop :=
  ∀ (g N : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), 2 ≤ N → symmetric_positive_definite_complex_matrix τ →
    symmetric_positive_definite_complex_matrix τ' → (∀ z, theta_proportional_gaussian_theta_transformations_3 N τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        theta_function_gaussian_theta_transformations_3 N τ' (R *ᵥ z + b) = Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • theta_function_gaussian_theta_transformations_3 N τ z

def main_implication_chain_gaussian_theta_transformations_12 : Prop :=
  theta_function_differentiable_gaussian_theta_transformations → theta_nonvanishing_gaussian_theta_transformations_4 → theta_proportional_implies_lattice_shift → theta_quasi_periodicity_gaussian_theta_transformations_3 →
    quasi_periodicity_implies_exp_form_gaussian_theta_transformations_3 → functional_equation_theta_ratio

def secondary_implication_chain_gaussian_theta_transformations : Prop :=
  theta_quasi_periodicity_gaussian_theta_transformations_3 → theta_nonvanishing_gaussian_theta_transformations_4 → functional_equation_theta_ratio → affine_theta_implies_symplectic

end bounded_height_framework_2.gaussian_theta_transformations
