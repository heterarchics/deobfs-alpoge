import Proofs.finite_place_constraint_basis
import Proofs.integral_lattice_basis_det

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Matrix

namespace matrix_determinant_valuation

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

omit [NumberField F] in
theorem diag_matrix_det (d : F) (B : Matrix (Fin n) (Fin n) F) :
    (block_diagonal_extend d B).det = d * B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [block_diagonal_extend, Fin.succAbove_zero, of_apply, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul]
  congr 1

theorem valuation_matrix_product_bound_matrix_determinant_valuation (w : FinitePlace F) {A B : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i k, w (A i k) ≤ 1) (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) :
    w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine integrality_statement.finite_place_sum_le_one_finite_place_integral_bounds w _ _ fun j _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one

theorem empty_matrix_measure_one (w : FinitePlace F) (B : Matrix (Fin 0) (Fin 0) F) :
    valuation_index_witt_vector_valuation_filtration_3 w B = 1 := by
  rw [valuation_index_witt_vector_valuation_filtration_3, AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
  intro a _ k
  exact k.elim0

end matrix_determinant_valuation

open matrix_determinant_valuation in
theorem holds_witt_vector_valuation_filtration_3_3 : matrix_determinant_valuation := by
  intro hP hU hB hE F _ _ n
  induction n with
  | zero =>
    intro w B _ _
    simp [empty_matrix_measure_one, Matrix.det_isEmpty]
  | succ n ih =>
    intro w B det_bound_divisibility hint
    obtain ⟨U, V, d, B', hU', hV', heq, hB'⟩ := hE F n w B hint
    have hidx : valuation_index_witt_vector_valuation_filtration_3 w B = valuation_index_witt_vector_valuation_filtration_3 w (U * B * V) := by
      rw [(hU F _ w V (U * B) hV').2, (hU F _ w U B hU').1]
    have h_det_product : (U * B * V).det = U.det * B.det * V.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    have h_bound_16 : U.det ≠ 0 := fun h => by simpa [h] using hU'.2
    have hV0 : V.det ≠ 0 := fun h => by simpa [h] using hV'.2
    have h_eq_identity : d * B'.det = U.det * B.det * V.det := by
      rw [← diag_matrix_det, ← heq, h_det_product]
    have H_product_rule : d * B'.det ≠ 0 := by
      rw [h_eq_identity]; exact mul_ne_zero (mul_ne_zero h_bound_16 det_bound_divisibility) hV0
    have hd : d ≠ 0 := left_ne_zero_of_mul H_product_rule
    have b_nonneg : B'.det ≠ 0 := right_ne_zero_of_mul H_product_rule
    have hint' : ∀ i k, w ((U * B * V) i k) ≤ 1 :=
      valuation_matrix_product_bound_matrix_determinant_valuation w (valuation_matrix_product_bound_matrix_determinant_valuation w hU'.1 hint) hV'.1
    have diagonal_neg_x : w d ≤ 1 := by
      have := hint' 0 0
      rwa [heq] at this
    have h_det_mul : w B.det = w d * w B'.det := by
      rw [← map_mul, h_eq_identity, map_mul, map_mul, hU'.2, hV'.2, one_mul, mul_one]
    rw [hidx, heq, hB, Nat.cast_mul, hP F w d hd diagonal_neg_x, ih w B' b_nonneg hB', h_det_mul, mul_inv]
