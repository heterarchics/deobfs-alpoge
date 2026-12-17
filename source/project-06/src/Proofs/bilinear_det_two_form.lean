module
public import Proofs.orbital_weight_coefficient

@[expose] public section

namespace valuation_height_bounds_3

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem det2_explicit_formula (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_trace_product_adjugate X Y = X 0 0 * Y 1 1 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1 + X 1 1 * Y 0 0 := by
  unfold matrix_trace_product_adjugate
  rw [Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem det2_symmetric (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrix_trace_product_adjugate X Y = matrix_trace_product_adjugate Y X := by
  rw [det2_explicit_formula, det2_explicit_formula]
  ring

theorem bilinear_form_add_left_valuation_height_bounds_5 (X X' Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_trace_product_adjugate (X + X') Y = matrix_trace_product_adjugate X Y + matrix_trace_product_adjugate X' Y := by
  simp only [det2_explicit_formula, Matrix.add_apply]
  ring

theorem det2_add_right (X Y Y' : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_trace_product_adjugate X (Y + Y') = matrix_trace_product_adjugate X Y + matrix_trace_product_adjugate X Y' := by
  simp only [det2_explicit_formula, Matrix.add_apply]
  ring

theorem bilinear_form_scalar_smul_right (c : ZMod p) (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_trace_product_adjugate X (c • Y) = c * matrix_trace_product_adjugate X Y := by
  simp only [det2_explicit_formula, Matrix.smul_apply, smul_eq_mul]
  ring

theorem bilinear_form_zero_right_valuation_height_bounds_5 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrix_trace_product_adjugate X 0 = 0 := by
  simp [det2_explicit_formula]

theorem bilinear_form_nonzero_witness {W : Matrix (Fin 2) (Fin 2) (ZMod p)} (hW : W ≠ 0) :
    ∃ Y, matrix_trace_product_adjugate Y W ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hW
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [det2_explicit_formula] using h !![0, 0; 0, 1]
  · simpa [det2_explicit_formula] using h !![0, 0; 1, 0]
  · simpa [det2_explicit_formula] using h !![0, 1; 0, 0]
  · simpa [det2_explicit_formula] using h !![1, 0; 0, 0]

theorem sum_std_add_char_orthogonality (W : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (matrix_trace_product_adjugate Y W) = if W = 0 then (p : ℂ) ^ 4 else 0 := by
  split_ifs with hW
  · subst hW
    simp only [bilinear_form_zero_right_valuation_height_bounds_5, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    change ((Fintype.card (Fin 2 → Fin 2 → ZMod p) : ℕ) : ℂ) = _
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  · have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    obtain ⟨Y₀, h_trace_mem⟩ := bilinear_form_nonzero_witness hW
    let f : Matrix (Fin 2) (Fin 2) (ZMod p) →+ ZMod p :=
      { toFun := fun Y => matrix_trace_product_adjugate Y W
        map_zero' := by rw [det2_symmetric, bilinear_form_zero_right_valuation_height_bounds_5]
        map_add' := fun Y Y' => bilinear_form_add_left_valuation_height_bounds_5 Y Y' W }
    have hψ : ZMod.stdAddChar.compAddMonoidHom f ≠ 1 := by
      intro h
      have h1 := congrArg (fun ψ : AddChar _ ℂ => ψ Y₀) h
      simp only [AddChar.compAddMonoidHom_apply, AddChar.one_apply] at h1
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h1
      exact h_trace_mem (ZMod.injective_stdAddChar h1)
    exact AddChar.sum_eq_zero_of_ne_one hψ

end valuation_height_bounds_3
