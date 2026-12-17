module
public import Proofs.theta_function_bidegree_pair
public import Proofs.theta_series_construction

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

abbrev derivation_index_type (g M : ℕ) : Type :=
  (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ⊕ (derivation_rank_kernel_structure g M × Fin g)

def derivative_component (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) (j : Fin g) : ℂ :=
  fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) z (Pi.single j 1) / (2 * Real.pi * Complex.I)

def evaluation_map_gaussian_theta_transformations_3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    derivation_index_type g M → ℂ :=
  Sum.elim (theta_function_gaussian_theta_transformations_2 M τ z) fun p => derivative_component M τ z p.1 p.2

def twisted_evaluation_map_gaussian_theta_transformations_3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ) (z : Fin g → ℂ) :
    derivation_index_type g M → ℂ :=
  Sum.elim (twisted_theta_function M τ σ ε z) fun p => ε p.1 * derivative_component M τ z (σ p.1) p.2

def polynomial_vanishing_transfer_property (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k →
    ∀ σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M, (∀ c, σ c = cone_element_scalar_mult hM k c) →
    ∀ Q : MvPolynomial (derivation_index_type g M) ℂ,
      (∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ z, eval (evaluation_map_gaussian_theta_transformations_3 M τ z) Q = 0) →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ' → ∀ z : Fin g → ℂ,
        eval (twisted_evaluation_map_gaussian_theta_transformations_3 M τ' σ (twisting_factor M k) z) (Q.map (φ : ℂ →+* ℂ)) = 0

def main_implication_gaussian_theta_transformations_4 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), polynomial_vanishing_transfer_property g M hM → automorphism_evaluation_identity g M hM

def index_to_coefficient : derivation_index_type g M → derivation_rank_kernel_structure g M :=
  Sum.elim (Sum.elim id id) Prod.fst

def index_is_derivative_flag : derivation_index_type g M → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun _ => true) fun _ => true

abbrev indexed_finite_type_gaussian_theta_transformations (m : derivation_index_type g M →₀ ℕ) : Type :=
  Σ x : derivation_index_type g M, Fin (m x)

def shifted_rational_vector {m : derivation_index_type g M →₀ ℕ} (n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ) (s : indexed_finite_type_gaussian_theta_transformations m) :
    Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((index_to_coefficient s.1).1 j : ℕ) : ℚ) / M

def sum_outer_product_matrix {m : derivation_index_type g M →₀ ℕ} (n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ) :
    Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => shifted_rational_vector n s j * shifted_rational_vector n s k

def filtered_vector_sum {m : derivation_index_type g M →₀ ℕ} (n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if index_is_derivative_flag s.1 then shifted_rational_vector n s else 0

def product_over_components {m : derivation_index_type g M →₀ ℕ} (n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ) : ℚ :=
  ∏ s, Sum.elim (fun _ => (1 : ℚ)) (fun p : derivation_rank_kernel_structure g M × Fin g => shifted_rational_vector n s p.2) s.1

def exponential_phase_factor {m : derivation_index_type g M →₀ ℕ} (n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, shifted_rational_vector n s j * (((index_to_coefficient s.1).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def constrained_tsum_complex (m : derivation_index_type g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ // sum_outer_product_matrix n = A ∧ filtered_vector_sum n = v},
    (product_over_components n.1 : ℂ) * exponential_phase_factor n.1

def polynomial_evaluation_via_tsum (Q : MvPolynomial (derivation_index_type g M) ℂ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ Q.support, Q.coeff m * constrained_tsum_complex m A v

def summability_and_hassum_property (g M : ℕ) : Prop :=
  0 < M → ∀ (Q : MvPolynomial (derivation_index_type g M) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
    Summable (fun galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖polynomial_evaluation_via_tsum Q galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z‖) ∧
      HasSum (fun galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          polynomial_evaluation_via_tsum Q galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z)
        (eval (evaluation_map_gaussian_theta_transformations_3 M τ z) Q)

def integrality_and_symmetry_property (g M : ℕ) : Prop :=
  0 < M → ∀ (m : derivation_index_type g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
    constrained_tsum_complex m A v ∈ cyclotomic_subfield M ∧
      (constrained_tsum_complex m A v ≠ 0 → A.IsSymm ∧
        (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧ ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def galois_compatibility_property (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k →
    ∀ σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M, (∀ c, σ c = cone_element_scalar_mult hM k c) →
    ∀ (Q : MvPolynomial (derivation_index_type g M) ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ' →
      HasSum (fun galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          φ (polynomial_evaluation_via_tsum Q galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2) * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ' z)
        (eval (twisted_evaluation_map_gaussian_theta_transformations_3 M τ' σ (twisting_factor M k) z) (Q.map (φ : ℂ →+* ℂ)))

def main_implication_gaussian_theta_transformations_5 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), summability_and_hassum_property g M → integrality_and_symmetry_property g M →
    rational_matrix_uniqueness g → galois_compatibility_property g M hM → polynomial_vanishing_transfer_property g M hM

end bounded_height_framework_2.gaussian_theta_transformations
