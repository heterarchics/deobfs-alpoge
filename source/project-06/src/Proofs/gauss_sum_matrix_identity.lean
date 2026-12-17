module
public import Proofs.bilinear_det_two_form

@[expose] public section

namespace valuation_height_bounds_3

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem gauss_sum_matrix_identity (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
        ZMod.stdAddChar (matrix_trace_product_adjugate X Y) * ZMod.stdAddChar (matrix_trace_product_adjugate Y Z) * f Z = f (-X) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have key : ∀ Y Z, ZMod.stdAddChar (matrix_trace_product_adjugate X Y) * ZMod.stdAddChar (matrix_trace_product_adjugate Y Z) * f Z =
      ZMod.stdAddChar (matrix_trace_product_adjugate Y (X + Z)) * f Z := by
    intro Y Z
    rw [det2_add_right, AddChar.map_add_eq_mul, det2_symmetric X Y]
  simp_rw [key]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_std_add_char_orthogonality, ite_mul, zero_mul, add_eq_zero_iff_neg_eq]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact inv_mul_cancel_left₀ (pow_ne_zero 4 hp) _

end valuation_height_bounds_3
