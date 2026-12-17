import Mathlib
import Proofs.analytic_matrix_cocycle
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

variable {g : ℕ} {p q : Type} [DecidableEq q]

private lemma block_diag_matrix_of_same_index (Hp : p → p → MvPolynomial (dimension_type g × dimension_type g) ℝ) (J : real_matrix g ℝ) :
    eval_polynomial_at_jacobian (fun a b : p × q => if a.2 = b.2 then Hp a.1 b.1 else 0) J =
      blockDiagonal fun _ : q => eval_polynomial_at_jacobian Hp J := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [eval_polynomial_at_jacobian, blockDiagonal_apply]
  · simp [eval_polynomial_at_jacobian, blockDiagonal_apply, h]

private lemma frechet_deriv_block_diagonal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Matrix p p ℝ) (x w : E) :
    matrix_fderiv ℝ (fun y => blockDiagonal fun _ : q => F y) x w = blockDiagonal fun _ : q => matrix_fderiv ℝ F x w := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [matrix_fderiv, blockDiagonal_apply]
  · simp [matrix_fderiv, blockDiagonal_apply, h]

private lemma block_diag_as_kronecker (M : Matrix p p ℝ) :
    (blockDiagonal fun _ : q => M) = kroneckerMap (fun x y => x * y) M (1 : Matrix q q ℝ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [blockDiagonal_apply, kroneckerMap_apply]
  · simp [blockDiagonal_apply, kroneckerMap_apply, one_apply, h]

theorem block_diagonal_representation_extension_instance : block_diagonal_representation_extension := by
  intro g p q _ _ _ _ R
  refine ⟨{ ρ := { toFun := fun γ => blockDiagonal fun _ : q => R.ρ γ
                   map_one' := by simp only [map_one]; exact blockDiagonal_one
                   map_mul' := fun a b => by simp only [map_mul]; exact blockDiagonal_mul _ _ }
            to_matrix_map := { toFun := fun a => blockDiagonal fun _ : q => R.to_matrix_map a
                               map_add' := fun a b => by simp only [map_add]; exact blockDiagonal_add _ _
                               map_smul' := fun c a => by
                                 simp only [map_smul, RingHom.id_apply]; exact blockDiagonal_smul c (fun _ : q => R.to_matrix_map a) }
            Hp := fun a b => if a.2 = b.2 then R.Hp a.1 b.1 else 0
            pos := ?_, inv := ?_, shift_deriv := ?_ }, fun γ => rfl, fun a => rfl⟩
  · intro v ratio_le_sum_cross
    rw [block_diag_matrix_of_same_index, block_diag_as_kronecker]
    exact (R.pos v ratio_le_sum_cross).kronecker PosDef.one
  · intro γ v ratio_le_sum_cross
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [block_diag_matrix_of_same_index, block_diag_matrix_of_same_index, blockDiagonal_map _ _ (Int.cast_zero),
      blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, R.inv γ v ratio_le_sum_cross]
  · intro v ratio_le_sum_cross w
    simp only [block_diag_matrix_of_same_index, LinearMap.coe_mk, AddHom.coe_mk]
    rw [frechet_deriv_block_diagonal, ← blockDiagonal_mul, R.shift_deriv v ratio_le_sum_cross w]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
