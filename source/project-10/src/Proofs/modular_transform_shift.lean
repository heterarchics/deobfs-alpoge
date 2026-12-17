module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def modular_transform_shift_divide (h i : ℕ) (τ : ℍ) : ℍ := ofComplex (((τ : ℂ) + i) / h)

theorem modular_transform_shift_divide_coe {h : ℕ} (hh : 0 < h) (i : ℕ) (τ : ℍ) :
    (modular_transform_shift_divide h i τ : ℂ) = ((τ : ℂ) + i) / h := by
  have hasFDeriv_im_of_hasDerivAt : 0 < (((τ : ℂ) + i) / h).im := by
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    simp only [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero, coe_im]
    exact div_pos τ.im_pos hh'
  simp [modular_transform_shift_divide, ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]

theorem modular_transform_equivariance {h i j : ℕ} (hh : 0 < h) {γ δ : SL(2, ℤ)}
    (hm : !![1, (i : ℤ); 0, (h : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (j : ℤ); 0, (h : ℤ)]) (τ : ℍ) :
    modular_transform_shift_divide h i (γ • τ) = δ • modular_transform_shift_divide h j τ := by
  have block_matrix_product_first_entry := congrFun (congrFun hm 0) 0
  have h_upper_unipotent_apply := congrFun (congrFun hm 0) 1
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun hm 1) 0
  have h_block_one := congrFun (congrFun hm 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at block_matrix_product_first_entry h_upper_unipotent_apply frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_block_one
  have hD : ((γ 1 0 : ℂ) * τ + γ 1 1) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    simpa [UpperHalfPlane.denom] using this
  apply UpperHalfPlane.ext
  rw [modular_transform_shift_divide_coe hh, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, modular_transform_shift_divide_coe hh]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  have h_diff : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h_second_5 : δ 1 1 = γ 1 1 - j * γ 1 0 := by
    apply mul_left_cancel₀ h_diff
    linear_combination -h_block_one + (j : ℤ) * frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  have g_leq_g_g : ((δ 0 0 : ℤ) : ℂ) = γ 0 0 + i * γ 1 0 := by exact_mod_cast block_matrix_product_first_entry.symm
  have weight_bound_via_dp_holds : ((δ 1 0 : ℤ) : ℂ) = h * γ 1 0 := by exact_mod_cast frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.symm
  have parameter_growth_conditions_hold : ((δ 1 1 : ℤ) : ℂ) = γ 1 1 - j * γ 1 0 := by exact_mod_cast h_second_5
  have indicator_divisor_bounds : (h : ℂ) * (δ 0 1 : ℤ) = γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * j := by
    rw [← block_matrix_product_first_entry] at h_upper_unipotent_apply
    exact_mod_cast (by linear_combination -h_upper_unipotent_apply : (h : ℤ) * δ 0 1 = γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * j)
  have hE : ((δ 1 0 : ℤ) : ℂ) * (((τ : ℂ) + j) / h) + (δ 1 1 : ℤ) = (γ 1 0 : ℂ) * τ + γ 1 1 := by
    rw [weight_bound_via_dp_holds, parameter_growth_conditions_hold]
    field_simp
    ring
  rw [hE, g_leq_g_g]
  have hD' : (τ : ℂ) * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  rw [indicator_divisor_bounds]
  field_simp
  ring

end valuation_height_bounds_4
