module
public import Proofs.cyclotomic_twisted_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

def two_congruence_implies_lattice_membership : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
    theta_proportional_gaussian_theta_transformations_3 2 τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (2 : ℂ) • shift_vector τ p q

def even_congruence_implies_lattice_membership : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 0 < N → 2 ∣ N → symmetric_positive_definite_complex_matrix τ →
    theta_proportional_gaussian_theta_transformations_3 N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • shift_vector τ p q

def congruence_lattice_implication_chain : Prop :=
  two_congruence_implies_lattice_membership → theta_nonvanishing_gaussian_theta_transformations_5 → even_congruence_implies_lattice_membership

end bounded_height_framework_2.gaussian_theta_transformations
