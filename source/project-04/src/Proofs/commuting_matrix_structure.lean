module
public import Proofs.trace_zero_det_identity

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem trace_zero_nonsingular_det.commuting_matrix_is_linear_combination_of_J (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : α * J = J * α) :
    ∃ x y : ZMod p, α = x • 1 + y • J := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (trace_zero_nonsingular_det.off_diagonal_product_nonzero left_kernel_of_one_minus_eps)
  have hd : J 1 1 = -J 0 0 := by
    have := left_kernel_of_one_minus_eps.1
    rw [trace_fin_two] at this
    linear_combination this
  have block_matrix_product_first_entry := congrFun (congrFun h 0) 0
  have h_upper_unipotent_apply := congrFun (congrFun h 0) 1
  simp only [mul_apply, Fin.sum_univ_two, hd] at block_matrix_product_first_entry h_upper_unipotent_apply
  refine ⟨α 0 0 - J 0 0 * α 0 1 / J 0 1, α 0 1 / J 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd] <;> field_simp
  · ring
  · linear_combination -block_matrix_product_first_entry
  · linear_combination -h_upper_unipotent_apply

theorem trace_zero_nonsingular_det.anticommuting_matrix_with_J_has_zero_trace (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : α.trace = 0 ∧ (α * J).trace = 0 := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (trace_zero_nonsingular_det.off_diagonal_product_nonzero left_kernel_of_one_minus_eps)
  have hd : J 1 1 = -J 0 0 := by
    have := left_kernel_of_one_minus_eps.1
    rw [trace_fin_two] at this
    linear_combination this
  have h' : α * J + J * α = 0 := by rw [h, neg_add_cancel]
  have block_matrix_product_first_entry := congrFun (congrFun h' 0) 0
  have h_upper_unipotent_apply := congrFun (congrFun h' 0) 1
  simp only [Matrix.add_apply, Matrix.zero_apply, mul_apply, Fin.sum_univ_two, hd] at block_matrix_product_first_entry h_upper_unipotent_apply
  have ht : α 0 0 + α 1 1 = 0 := by
    have : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination h_upper_unipotent_apply
    exact (mul_eq_zero.mp this).resolve_left hb
  refine ⟨by rw [trace_fin_two]; exact ht, ?_⟩
  rw [trace_fin_two]
  simp only [mul_apply, Fin.sum_univ_two, hd]
  linear_combination block_matrix_product_first_entry - J 0 0 * ht

end valuation_height_bounds_4.entropy_structure
