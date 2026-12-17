module
public import Proofs.gaussian_theta_main_conclusion
public import Proofs.congruence_lattice_membership
public import Proofs.gaussian_theta_transformations_11

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix MvPolynomial Complex

def matrix_eigenvalue_homogeneous_prop : Prop :=
  ∀ g : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ y : derivation_rank_kernel_structure g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (derivation_rank_kernel_structure g 2) ℂ, G.IsHomogeneous k →
        (∀ z, eval (theta_function_gaussian_theta_transformations_3 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • theta_function_gaussian_theta_transformations_3 2 τ z

def eventual_theta_transitivity : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix τ' →
      (∀ p q, theta_proportional_gaussian_theta_transformations_3 2 τ τ' (combined_index_map τ M p q) (combined_index_map τ' M p q)) →
        ∀ z, ∃ z', theta_proportional_gaussian_theta_transformations_3 2 τ τ' z z'

def main_theorem_1_gaussian_theta_transformations : Prop :=
  homogeneous_vanishing_on_special_points_gaussian_theta_transformations → theta_nonvanishing_gaussian_theta_transformations_5 → matrix_eigenvalue_homogeneous_prop → eventual_theta_transitivity

def theta_equiv_is_affine : Prop :=
  ∀ (g : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix τ' →
    (∀ z, ∃ z', theta_proportional_gaussian_theta_transformations_3 2 τ τ' z z') →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, theta_proportional_gaussian_theta_transformations_3 2 τ τ' z (R *ᵥ z + b)

def affine_theta_transform_formula : Prop :=
  ∀ (g : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix τ' →
    (∀ z, theta_proportional_gaussian_theta_transformations_3 2 τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        theta_function_gaussian_theta_transformations_3 2 τ' (R *ᵥ z + b) =
          Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • theta_function_gaussian_theta_transformations_3 2 τ z

def main_theorem_2_gaussian_theta_transformations : Prop :=
  theta_function_differentiable_gaussian_theta_transformations → theta_nonvanishing_gaussian_theta_transformations_5 → two_congruence_implies_lattice_membership →
    theta_quasi_periodicity_gaussian_theta_transformations_3 → quasi_periodicity_implies_exp_form_gaussian_theta_transformations_3 → affine_theta_transform_formula

def theta_equiv_implies_symplectic : Prop :=
  ∀ (g M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 0 < M → 2 ∣ M → symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix τ' →
    (∀ z, theta_proportional_gaussian_theta_transformations_3 2 τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ combined_index_map τ M p q + b = combined_index_map τ' M p q + ((2 : ℕ) : ℂ) • shift_vector τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      congruent_identity_mod_n (M * 2) γ ∧ τ' = numerator_block γ τ

def main_theorem_3_gaussian_theta_transformations : Prop :=
  theta_quasi_periodicity_gaussian_theta_transformations_3 → theta_nonvanishing_gaussian_theta_transformations_5 → affine_theta_transform_formula →
    theta_equiv_implies_symplectic

def nonvanishing_theta_coefficient : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M), 0 < M → 2 ∣ M →
    symmetric_positive_definite_complex_matrix τ → ∃ c', congruent_mod_M_over_N M 2 c c' ∧ theta_series_zero_linear_term M τ c' ≠ 0

def main_theorem_4_gaussian_theta_transformations : Prop :=
  theta_nonvanishing_gaussian_theta_transformations_5 → nonvanishing_theta_coefficient

def eventual_symplectic_relation : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix τ' → theta_proportional_gaussian_theta_transformations_2 M τ τ' →
      ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
        congruent_identity_mod_n (M * 2) γ ∧ τ' = numerator_block γ τ

def main_theorem_5_2 : Prop :=
  theta_modular_transformation_gaussian_theta_transformations_3 → eventual_theta_transitivity → theta_equiv_is_affine →
    two_congruence_implies_lattice_membership → theta_equiv_implies_symplectic → eventual_symplectic_relation

def main_theorem_six_symplectic_theta : Prop :=
  eventual_symplectic_relation → theta_transformation_property_gaussian_theta_transformations_2 → nonvanishing_theta_coefficient →
    existence_of_zprime_for_related_matrices

def main_theorem_seven_invariant_equality : Prop :=
  eventual_symplectic_relation → theta_transformation_property_gaussian_theta_transformations_2 → nonvanishing_theta_coefficient →
    theta_nonvanishing_gaussian_theta_transformations_5 → even_congruence_implies_lattice_membership → symplectic_theta_determinant_condition_gaussian_theta_transformations_3 →
      invariant_equality_conjecture

def main_theorem_eight_automorphic_approximation : Prop :=
  eventual_symplectic_relation → even_congruence_implies_lattice_membership → automorphic_form_convergence_condition →
    nonvanishing_theta_coefficient → approximation_near_reference_property

def main_theorem_nine_theta_transformation_uniqueness : Prop :=
  even_congruence_implies_lattice_membership → theta_nonvanishing_gaussian_theta_transformations_5 → theta_transformation_uniqueness

def main_theorem_ten_vanishing_twisted_eval : Prop :=
  zero_locus_membership_prop → nonvanishing_on_divisible_level → finset_preservation_under_sigma → theta_nonvanishing_gaussian_theta_transformations_5 →
    existence_of_zprime_for_related_matrices → norm_and_identity_conditions →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      vanishing_of_twisted_eval g M hM → proportional_twist_relation g M hM

def eventually_divisible_by_threshold_gaussian_theta_transformations_3 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → monic_polynomial_annihilation_property_gaussian_theta_transformations g M

end bounded_height_framework_2.gaussian_theta_transformations
