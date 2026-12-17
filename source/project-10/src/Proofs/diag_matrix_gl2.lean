module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
noncomputable def diag_matrix_gl2 (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, (p : ℝ)] (by simp [Matrix.det_fin_two, NeZero.ne])

theorem diag_matrix_eq_one_p (p : ℕ) [NeZero p] :
    ((diag_matrix_gl2 p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, (p : ℝ)] :=
  rfl

end valuation_height_bounds_4
