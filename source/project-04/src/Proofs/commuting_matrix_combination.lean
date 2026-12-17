module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

theorem Matrix.commuting_2x2_matrix_linear_combination {F : Type*} [Field F]
    {A M : Matrix (Fin 2) (Fin 2) F} (hA : ∀ s : F, A ≠ s • 1) (h : Commute M A) :
    ∃ a b : F, M = a • 1 + b • A := by
  have e : ∀ i j, (M * A) i j = (A * M) i j := fun i j => by rw [h.eq]
  have h_val_bound_13 := e 0 0
  have height_zero_one_bound := e 0 1
  have eval_sum_result := e 1 0
  have hd_one_one := e 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h_val_bound_13 height_zero_one_bound eval_sum_result hd_one_one
  by_cases hb : A 0 1 = 0
  · by_cases hc : A 1 0 = 0
    · have block_sign_matrix : A 0 0 - A 1 1 ≠ 0 := by
        intro block_sign_matrix
        refine hA (A 0 0) ?_
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc, sub_eq_zero.mp block_sign_matrix]
      have hy : M 0 1 * (A 0 0 - A 1 1) = 0 := by
        linear_combination (-1 : F) * height_zero_one_bound + M 0 0 * hb - M 1 1 * hb
      have hz : M 1 0 * (A 0 0 - A 1 1) = 0 := by
        linear_combination eval_sum_result - M 1 1 * hc + M 0 0 * hc
      have hy' := (mul_eq_zero.mp hy).resolve_right block_sign_matrix
      have hz' := (mul_eq_zero.mp hz).resolve_right block_sign_matrix
      refine ⟨M 0 0 - (M 0 0 - M 1 1) / (A 0 0 - A 1 1) * A 0 0,
        (M 0 0 - M 1 1) / (A 0 0 - A 1 1), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, hy', hz']
      field_simp
      ring
    · refine ⟨M 0 0 - M 1 0 / A 1 0 * A 0 0, M 1 0 / A 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · field_simp
        linear_combination -hd_one_one
      · field_simp
      · field_simp
        linear_combination eval_sum_result
  · refine ⟨M 0 0 - M 0 1 / A 0 1 * A 0 0, M 0 1 / A 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · field_simp
    · field_simp
      linear_combination -h_val_bound_13
    · field_simp
      linear_combination -height_zero_one_bound
