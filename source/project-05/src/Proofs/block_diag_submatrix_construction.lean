import Proofs.affine_spec_factorization
import Proofs.computable_function_closure

namespace matrix_quadratic_forms

open Matrix

def fin_mul_four_equiv_sigma (h : ℕ) : Fin (h * 4) ≃ Σ _ : Fin 4, Fin h :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

def block_diagonal_submatrix_matrix_quadratic_forms_2 {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) : Matrix (Fin (h * 4)) (Fin (h * 4)) ℂ :=
  (blockDiagonal' fun _ : Fin 4 => Ω).submatrix (fin_mul_four_equiv_sigma h) (fin_mul_four_equiv_sigma h)

end matrix_quadratic_forms
