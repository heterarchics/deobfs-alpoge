import Proofs.polarization_effective_bound

namespace matrix_quadratic_forms_2

open Matrix

def fin_mul_four_equiv_sigma (h : ℕ) : Fin (h * 4) ≃ Σ _ : Fin 4, Fin h :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

def block_diagonal_submatrix_matrix_quadratic_forms_2 {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) : Matrix (Fin (h * 4)) (Fin (h * 4)) ℂ :=
  (blockDiagonal' fun _ : Fin 4 => Ω).submatrix (fin_mul_four_equiv_sigma h) (fin_mul_four_equiv_sigma h)

def complexity_prop : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, bounded_dim_predicate n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, is_polarizable_by Λ Ω ∧ ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop,
    bounded_dim_predicate (H n) P → ∃ Λ', P Λ' ∧ isomorphic_lattices Λ' (lattice_from_period_matrix_abelian_variety_classification (block_diagonal_submatrix_matrix_quadratic_forms_2 Ω))

end matrix_quadratic_forms_2
