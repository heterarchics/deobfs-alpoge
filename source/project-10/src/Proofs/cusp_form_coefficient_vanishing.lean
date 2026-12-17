module
public import Proofs.diag_matrix_gl2
public import Proofs.cusp_form_vanishing

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem cusp_form_coefficient_vanishing {M p : ℕ} [NeZero p] (hp : p.Prime)
    (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : coeffs_match_qexpansion f a)
    (hT : (⇑f ∣[(2 : ℤ)] diag_matrix_gl2 p) ∣[(2 : ℤ)] ModularGroup.T = ⇑f ∣[(2 : ℤ)] diag_matrix_gl2 p) :
    a 1 = 0 := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h_map_algebra : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have det_bound_divisibility : (diag_matrix_gl2 p).det.val = p := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, diag_matrix_eq_one_p, Matrix.det_fin_two]
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ z : ℍ, ((diag_matrix_gl2 p • z : ℍ) : ℂ) = (z : ℂ) / p := fun z ↦ by
    rw [coe_smul_of_det_pos (det_bound_divisibility ▸ hpos)]
    simp [num, denom, diag_matrix_eq_one_p]
  have h_discriminant_div : ∀ z : ℍ,
      (⇑f ∣[(2 : ℤ)] diag_matrix_gl2 p) z = f (diag_matrix_gl2 p • z) * (p : ℂ)⁻¹ := fun z ↦ by
    rw [ModularForm.slash_apply, det_bound_divisibility]
    simp [σ, det_bound_divisibility, hpos, denom, diag_matrix_eq_one_p]
    field_simp
  have hvadd : ∀ τ : ℍ, f ((((1 : ℤ) : ℝ) / p) +ᵥ τ) = f τ := fun τ ↦ by
    let w : ℍ := ⟨(p : ℂ) * τ, by simpa [hpos] using τ.im_pos⟩
    have e1 : diag_matrix_gl2 p • w = τ := by
      ext
      rw [aeval_scaling_homogeneous_norm_and_integral_dependence]
      simp [w]
      field_simp
    have e2 : diag_matrix_gl2 p • ((1 : ℝ) +ᵥ w) = (((1 : ℤ) : ℝ) / p) +ᵥ τ := by
      ext
      rw [aeval_scaling_homogeneous_norm_and_integral_dependence, coe_vadd, coe_vadd]
      simp [w]
      field_simp
    have h_moller : denom (ModularGroup.T : GL (Fin 2) ℝ) (w : ℂ) = 1 := by
      rw [ModularGroup.denom_apply]
      simp [ModularGroup.coe_T]
    have h1 := congrFun hT w
    rw [ModularForm.SL_slash_apply, h_discriminant_div, h_discriminant_div, modular_T_smul, e1, e2] at h1
    rw [h_moller, one_zpow, mul_one] at h1
    exact mul_right_cancel₀ (inv_ne_zero h_map_algebra) (by simpa using h1)
  have h₁ := cusp_form_coeff_one_vanishes hp f 1 (by exact_mod_cast hp.not_dvd_one) hvadd
  rw [hf 1] at h₁
  exact_mod_cast h₁

end valuation_height_bounds_4
