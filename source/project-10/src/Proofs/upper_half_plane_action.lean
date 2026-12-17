module
public import Proofs.modular_independence

@[expose] public section

namespace valuation_height_bounds_4

open Real UpperHalfPlane

theorem slash_action_coeq (M : ℕ) (τ : ℍ) :
    ((lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ) : ℂ) = τ / ((M : ℂ) * τ + 1) := by
  rw [coe_specialLinearGroup_apply]
  simp [lower_unipotent_matrix_valuation_height_bounds_5_3]

theorem M_times_tau_im_le_norm (M : ℕ) (τ : ℍ) : (M : ℝ) * τ.im ≤ ‖(M : ℂ) * τ + 1‖ := by
  have h := Complex.abs_im_le_norm ((M : ℂ) * τ + 1)
  have hasFDeriv_im_of_hasDerivAt : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [hasFDeriv_im_of_hasDerivAt, abs_of_nonneg (by positivity)] at h
  exact h

private theorem im_of_smul_eq_div_norm_sq (M : ℕ) (τ : ℍ) :
    (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ).im = τ.im / Complex.normSq ((M : ℂ) * τ + 1) := by
  rw [← UpperHalfPlane.coe_im, slash_action_coeq, Complex.div_im]
  have hasFDeriv_re_of_hasDerivAt : ((M : ℂ) * τ + 1).re = (M : ℝ) * τ.re + 1 := by simp
  have hasFDeriv_im_of_hasDerivAt : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  field_simp
  ring

theorem im_of_smul_lower_bound (M : ℕ) (hM : 1 ≤ M) (τ : ℍ)
    (h : |(M : ℝ) * τ.re + 1| ≤ M * τ.im) :
    1 / (2 * (M : ℝ) ^ 2 * τ.im) ≤ (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ).im := by
  have hy : 0 < τ.im := τ.im_pos
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN : Complex.normSq ((M : ℂ) * τ + 1) = ((M : ℝ) * τ.re + 1) ^ 2 + ((M : ℝ) * τ.im) ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  have hsq : ((M : ℝ) * τ.re + 1) ^ 2 ≤ ((M : ℝ) * τ.im) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hpos : 0 < Complex.normSq ((M : ℂ) * τ + 1) := by
    rw [hN]
    have : 0 < ((M : ℝ) * τ.im) ^ 2 := by positivity
    positivity
  rw [im_of_smul_eq_div_norm_sq, div_le_div_iff₀ (by positivity) hpos, hN]
  nlinarith

end valuation_height_bounds_4
