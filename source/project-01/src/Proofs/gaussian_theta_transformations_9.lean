module
public import Proofs.spinning_action_symplectic

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix MvPolynomial Complex

variable {g : ℕ}

def theta_function_gaussian_theta_transformations_3 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : derivation_rank_kernel_structure g N → ℂ :=
  fun c => theta_series_with_shift_gaussian_theta_transformations_3 N τ z c

def shift_vector (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (τ *ᵥ fun j => (p j : ℂ)) + fun j => (q j : ℂ)

def combined_index_map (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (K : ℂ)⁻¹ • shift_vector τ p q

def theta_proportional_gaussian_theta_transformations_3 (N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ theta_function_gaussian_theta_transformations_3 N τ' z' = κ • theta_function_gaussian_theta_transformations_3 N τ z

def congruent_mod_M_over_N (M N : ℕ) (c c' : derivation_rank_kernel_structure g M) : Prop :=
  ∀ j, ((M / N : ℕ) : ℤ) ∣ ((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ) ∧
    ((M / N : ℕ) : ℤ) ∣ ((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ)

def theta_quasi_periodicity_gaussian_theta_transformations_3 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : derivation_rank_kernel_structure g N), τ.IsSymm →
    theta_series_with_shift_gaussian_theta_transformations_3 N τ (z + shift_vector τ p q) c =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        theta_series_with_shift_gaussian_theta_transformations_3 N τ z c

def theta_modular_transformation_gaussian_theta_transformations_3 : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ), 0 < M → N ∣ M →
    τ.IsSymm → τ'.IsSymm → theta_proportional_gaussian_theta_transformations_2 M τ τ' →
      theta_proportional_gaussian_theta_transformations_3 N τ τ' (combined_index_map τ M p q) (combined_index_map τ' M p q)

def theta_nonvanishing_gaussian_theta_transformations_4 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → symmetric_positive_definite_complex_matrix τ →
    theta_function_gaussian_theta_transformations_3 N τ z ≠ 0

def theta_proportional_implies_lattice_shift : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 2 ≤ N → symmetric_positive_definite_complex_matrix τ →
    theta_proportional_gaussian_theta_transformations_3 N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • shift_vector τ p q

def theta_derivatives_linearly_independent : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → symmetric_positive_definite_complex_matrix τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (theta_function_gaussian_theta_transformations_3 N τ z) fun j c =>
        fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 N τ w c) z (Pi.single j 1)

def theta_nonvanishing_gaussian_theta_transformations_5 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → symmetric_positive_definite_complex_matrix τ →
    theta_function_gaussian_theta_transformations_3 N τ z ≠ 0

def theta_derivative_linear_independence_gaussian_theta_transformations : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → symmetric_positive_definite_complex_matrix τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (theta_function_gaussian_theta_transformations_3 N τ z) fun j c =>
        fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 N τ w c) z (Pi.single j 1)

def homogeneous_vanishing_on_special_points_gaussian_theta_transformations : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (derivation_rank_kernel_structure g N) ℂ), symmetric_positive_definite_complex_matrix τ →
      G.IsHomogeneous k → (∀ p q, eval (theta_function_gaussian_theta_transformations_3 N τ (combined_index_map τ m p q)) G = 0) →
        ∀ z, eval (theta_function_gaussian_theta_transformations_3 N τ z) G = 0

def homogeneous_vanishing_N_ge_2 : Prop :=
  ∀ g N k : ℕ, 2 ≤ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (derivation_rank_kernel_structure g N) ℂ), symmetric_positive_definite_complex_matrix τ →
      G.IsHomogeneous k → (∀ p q, eval (theta_function_gaussian_theta_transformations_3 N τ (combined_index_map τ m p q)) G = 0) →
        ∀ z, eval (theta_function_gaussian_theta_transformations_3 N τ z) G = 0

def theta_zero_locus_is_line : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ y : derivation_rank_kernel_structure g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (derivation_rank_kernel_structure g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (theta_function_gaussian_theta_transformations_3 N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • theta_function_gaussian_theta_transformations_3 N τ z

def theta_equivalence_periodic : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix τ' →
      (∀ p q, theta_proportional_gaussian_theta_transformations_3 N τ τ' (combined_index_map τ M p q) (combined_index_map τ' M p q)) →
        ∀ z, ∃ z', theta_proportional_gaussian_theta_transformations_3 N τ τ' z z'

def main_implication_chain_1_gaussian_theta_transformations : Prop :=
  homogeneous_vanishing_N_ge_2 → theta_nonvanishing_gaussian_theta_transformations_4 → theta_zero_locus_is_line → theta_equivalence_periodic

def existence_differentiable_theta_correspondence : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), 2 ≤ N → symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix τ' →
    (∀ z, ∃ z', theta_proportional_gaussian_theta_transformations_3 N τ τ' z z') →
      ∃ F : (Fin g → ℂ) → Fin g → ℂ, Differentiable ℂ F ∧ ∀ z, theta_proportional_gaussian_theta_transformations_3 N τ τ' z (F z)

def main_implication_chain_2_gaussian_theta_transformations : Prop :=
  theta_proportional_implies_lattice_shift → theta_derivatives_linearly_independent → theta_nonvanishing_gaussian_theta_transformations_4 → existence_differentiable_theta_correspondence

def continuous_theta_map_quasi_periodicity : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 2 ≤ N →
    symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix τ' → Continuous F → (∀ z, theta_proportional_gaussian_theta_transformations_3 N τ τ' z (F z)) →
      ∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z,
        F (z + (N : ℂ) • shift_vector τ p q) = F z + μ

def main_implication_chain_3_gaussian_theta_transformations : Prop :=
  theta_quasi_periodicity_gaussian_theta_transformations_3 → theta_proportional_implies_lattice_shift → continuous_theta_map_quasi_periodicity

def periodic_differentiable_is_affine : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 0 < K → symmetric_positive_definite_complex_matrix τ →
    Differentiable ℂ F →
    (∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z, F (z + (K : ℂ) • shift_vector τ p q) = F z + μ) →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, F z = R *ᵥ z + b

def affine_theta_implies_symplectic : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 2 ≤ N → 0 < M → N ∣ M → symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix τ' →
    (∀ z, theta_proportional_gaussian_theta_transformations_3 N τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ combined_index_map τ M p q + b = combined_index_map τ' M p q + (N : ℂ) • shift_vector τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      congruent_identity_mod_n (M * N) γ ∧ τ' = numerator_block γ τ

def theta_transformation_under_symplectic : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      congruent_identity_mod_n (M * N) γ → ∃ ε : derivation_rank_kernel_structure g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', congruent_mod_M_over_N M N c c' → ε c = ε c') ∧
        ∀ τ, symmetric_positive_definite_complex_matrix τ → ∃ κ : ℂ, κ ≠ 0 ∧
          ∀ c, theta_series_zero_linear_term M (numerator_block γ τ) c = κ * ε c * theta_series_zero_linear_term M τ c

def theta_constant_nonvanishing_reduction : Prop :=
  ∀ (g N M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M), 2 ≤ N → 0 < M →
    N ∣ M → symmetric_positive_definite_complex_matrix τ → ∃ c', congruent_mod_M_over_N M N c c' ∧ theta_series_zero_linear_term M τ c' ≠ 0

def main_implication_chain_4_gaussian_theta_transformations : Prop :=
  theta_nonvanishing_gaussian_theta_transformations_4 → theta_constant_nonvanishing_reduction

end bounded_height_framework_2.gaussian_theta_transformations
