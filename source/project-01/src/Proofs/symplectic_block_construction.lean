module

public import Proofs.symplectic_action_blocks
public import Proofs.schur_complement_transform
public import Mathlib.LinearAlgebra.Matrix.Block
public import Proofs.symplectic_integer_matrix

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix

variable {g : ℕ}

def symplectic_upper_block_gaussian_theta_transformations (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.aeval_translation_invariance_lattice_reduction_congruence g k).choose

theorem symplectic_upper_block_membership (k : ℤ) : symplectic_upper_block_gaussian_theta_transformations g k ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.aeval_translation_invariance_lattice_reduction_congruence g k).choose_spec.1

theorem symplectic_upper_block_action (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    symplectic_action (symplectic_upper_block_gaussian_theta_transformations g k) τ = τ + Matrix.single 0 0 (k : ℂ) :=
  (iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.aeval_translation_invariance_lattice_reduction_congruence g k).choose_spec.2 τ

open Classical in
def symplectic_from_unimodular (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  if h : IsUnit U.det then (iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.witt_vector_has_unit_coefficient g U h).choose else 1

theorem symplectic_from_unimodular_membership {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    symplectic_from_unimodular U ∈ symplecticGroup (Fin g) ℤ := by
  rw [symplectic_from_unimodular, dif_pos hU]
  exact (iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.witt_vector_has_unit_coefficient g U hU).choose_spec.1

theorem symplectic_from_unimodular_action {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplectic_action (symplectic_from_unimodular U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  rw [symplectic_from_unimodular, dif_pos hU]
  exact (iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.witt_vector_has_unit_coefficient g U hU).choose_spec.2 τ

def symplectic_lower_block_gaussian_theta_transformations (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.symplectic_schur_complement_action_lattice_reduction_congruence_2 g).choose

theorem symplectic_lower_block_membership : symplectic_lower_block_gaussian_theta_transformations g ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.symplectic_schur_complement_action_lattice_reduction_congruence_2 g).choose_spec.1

theorem symplectic_lower_block_det (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (matrix_lower_left_times_tau_plus_lower_right (symplectic_lower_block_gaussian_theta_transformations g) τ).det = τ 0 0 :=
  ((iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.symplectic_schur_complement_action_lattice_reduction_congruence_2 g).choose_spec.2 τ).1

theorem symplectic_lower_block_inverse_action {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    symplectic_action (symplectic_lower_block_gaussian_theta_transformations g) τ = matrix_invert_step τ :=
  ((iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.symplectic_schur_complement_action_lattice_reduction_congruence_2 g).choose_spec.2 τ).2 h

end bounded_height_framework_2.gaussian_theta_transformations
