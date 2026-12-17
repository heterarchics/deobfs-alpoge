import Proofs.polarization_effective_bound

namespace matrix_quadratic_forms_2

open Matrix NumberField galois_stabilizer_spec

variable {κ : Type} [Fintype κ] {g : ℕ}

noncomputable def block_diagonal_matrix_expansion (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin (g * 4)) ((Fin g ⊕ Fin g) × Fin 4) ℂ :=
  (blockDiagonal fun _ : Fin 4 => extend_omega Ω).submatrix finProdFinEquiv.symm id

def periodicity_data (P : Matrix (Fin g) κ ℂ) (W : Matrix (Fin g) (Fin g) ℂ) : Prop := ring_automorphism_lifting.K.symmetric_positive_definite_imaginary W ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ z, z ∈ lattice_from_period_matrix_abelian_variety_classification W ↔ ∃ m : κ → ℤ, N *ᵥ z = P *ᵥ fun i => (m i : ℂ)

def computable_lattice_number_field_bound : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ n M, M ≠ 0 → 8 ∣ M → bounded_dim_predicate n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, is_polarizable_by Λ Ω ∧ ∀ W, periodicity_data (block_diagonal_matrix_expansion Ω) W →
    ∃ (L : field_structure_def) (_ : NumberField L) (z : theta_data_structure (8 * g * 4) M L), z.Ω = W ∧ Module.finrank ℚ L ≤ D (n + M) ∧
      Real.log |(discr L : ℝ)| ≤ D (n + M)

end matrix_quadratic_forms_2
