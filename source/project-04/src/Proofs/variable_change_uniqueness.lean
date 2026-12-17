module
public import Proofs.torsion_bound_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

theorem variable_change_u_squared_unique {K : Type} [Field K] [CharZero K] {V W : WeierstrassCurve K}
    (hc₄ : V.c₄ ≠ 0) (c6_ne_zero_2 : V.c₆ ≠ 0) {C C' : WeierstrassCurve.VariableChange K} (h : C • V = W)
    (h' : C' • V = W) : (C'.u : K) ^ 2 = (C.u : K) ^ 2 ∧ C'.r = C.r := by
  have intro_hypothesis_7 : C • V = C' • V := h.trans h'.symm
  have h4 := congrArg WeierstrassCurve.c₄ intro_hypothesis_7
  have reduction_coordinate_height_dichotomy := congrArg WeierstrassCurve.c₆ intro_hypothesis_7
  have h2 := congrArg WeierstrassCurve.b₂ intro_hypothesis_7
  simp only [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_c₆,
    WeierstrassCurve.variableChange_b₂, Units.val_inv_eq_inv_val] at h4 reduction_coordinate_height_dichotomy h2
  have hx0 : ((C.u : K)⁻¹) ≠ 0 := inv_ne_zero C.u.ne_zero
  have hy0 : ((C'.u : K)⁻¹) ≠ 0 := inv_ne_zero C'.u.ne_zero
  have bounded_rational_projection_with_lifting_main_implication_chains : ((C.u : K)⁻¹) ^ 4 = ((C'.u : K)⁻¹) ^ 4 := mul_right_cancel₀ hc₄ h4
  have nonzero_weight_existence_main_implication_chains_2 : ((C.u : K)⁻¹) ^ 6 = ((C'.u : K)⁻¹) ^ 6 := mul_right_cancel₀ c6_ne_zero_2 reduction_coordinate_height_dichotomy
  have e2 : ((C.u : K)⁻¹) ^ 2 = ((C'.u : K)⁻¹) ^ 2 := by
    refine mul_right_cancel₀ (pow_ne_zero 4 hx0) ?_
    calc ((C.u : K)⁻¹) ^ 2 * ((C.u : K)⁻¹) ^ 4 = ((C.u : K)⁻¹) ^ 6 := by ring
      _ = ((C'.u : K)⁻¹) ^ 6 := nonzero_weight_existence_main_implication_chains_2
      _ = ((C'.u : K)⁻¹) ^ 2 * ((C'.u : K)⁻¹) ^ 4 := by ring
      _ = ((C'.u : K)⁻¹) ^ 2 * ((C.u : K)⁻¹) ^ 4 := by rw [bounded_rational_projection_with_lifting_main_implication_chains]
  refine ⟨?_, ?_⟩
  · rw [inv_pow, inv_pow, _root_.inv_inj] at e2
    exact e2.symm
  · rw [e2] at h2
    have hb := mul_left_cancel₀ (pow_ne_zero 2 hy0) h2
    have h12 : (12 : K) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h12 (by linear_combination -hb)

end valuation_height_bounds_4.entropy_structure
