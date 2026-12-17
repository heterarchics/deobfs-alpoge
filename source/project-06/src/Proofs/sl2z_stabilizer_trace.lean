module
public import Proofs.modular_valuation_height

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma fixed_point_quadratic_equation_valuation_height_bounds_5_2 (U : SL(2, ℤ)) (z : ℍ) (h : U • z = z) :
    ((U.1 1 0 : ℤ) : ℂ) * (z : ℂ) ^ 2 + ((U.1 1 1 - U.1 0 0 : ℤ) : ℂ) * z - ((U.1 0 1 : ℤ) : ℂ) = 0 := by
  have h1 := congrArg (fun w : ℍ => (w : ℂ)) h
  simp only [coe_specialLinearGroup_apply, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    at h1
  have hd : ((U.1 1 0 : ℤ) : ℂ) * z + ((U.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro hd
    rw [hd, div_zero] at h1
    exact z.ne_zero h1.symm
  rw [div_eq_iff hd] at h1
  push_cast
  linear_combination -h1

private lemma scalar_matrix_characterization (U : SL(2, ℤ)) (eval_sum_result : U.1 1 0 = 0) (height_zero_one_bound : U.1 0 1 = 0)
    (hd_one_one : U.1 1 1 = U.1 0 0) : U.1 = U.1 0 0 • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eval_sum_result, height_zero_one_bound, hd_one_one]

theorem trace_of_stabilizer_in_sl2z (c : ℕ) (U : SL(2, ℤ)) (hU : U • special_point_in_upper_half_plane c = special_point_in_upper_half_plane c)
    (hns : ∀ s : ℤ, U.1 ≠ s • 1) :
    (c = 0 → U.1.trace = 1 ∨ U.1.trace = -1) ∧ (c ≠ 0 → U.1.trace = 0) := by
  have hq := fixed_point_quadratic_equation_valuation_height_bounds_5_2 U _ hU
  have det_bound_divisibility : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by
    have := U.2
    rwa [Matrix.det_fin_two] at this
  have eval2_homogeneous_scaling_compatible_embedding_lifting := fun eval_sum_result height_zero_one_bound hd_one_one => hns _ (scalar_matrix_characterization U eval_sum_result height_zero_one_bound hd_one_one)
  rw [Matrix.trace_fin_two]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hz : ((special_point_in_upper_half_plane c : ℍ) : ℂ) = -1 / 2 + ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
      simp [special_point_in_upper_half_plane, hc]
    rw [hz] at hq
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs : √3 ≠ 0 := by positivity
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hq
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im hq
    simp [pow_two] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
    generalize U.1 0 0 = a at *
    generalize U.1 0 1 = b at *
    generalize U.1 1 0 = e at *
    generalize U.1 1 1 = f at *
    have hfe : (f : ℝ) - a = e := by
      have : ((f : ℝ) - a - e) * √3 = 0 := by linear_combination 2 * hasFDeriv_im_of_hasDerivAt
      have := (mul_eq_zero.mp this).resolve_right hs
      linarith
    have h_idempotent_4 : f - a = e := by exact_mod_cast hfe
    have im_lower_bound_relaxation : √3 / 2 * (√3 / 2) = 3 / 4 := by linear_combination h3 / 4
    rw [im_lower_bound_relaxation] at hasFDeriv_re_of_hasDerivAt
    have hb : (b : ℝ) = -e := by linarith
    have hb' : b = -e := by exact_mod_cast hb
    subst hb'
    have hf : f = a + e := by omega
    subst hf
    have ha : 3 * a ^ 2 ≤ 4 := by nlinarith [sq_nonneg (a + 2 * e)]
    have he : 3 * e ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * a + e)]
    have imaginary_part_inequality : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have he1 : -1 ≤ e ∧ e ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := imaginary_part_inequality
    obtain ⟨he1, e2_intertwining⟩ := he1
    interval_cases a <;> interval_cases e <;> simp_all
  · have hz : ((special_point_in_upper_half_plane c : ℍ) : ℂ) = Complex.I := by
      simp [special_point_in_upper_half_plane, hc]
    rw [hz] at hq
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hq
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im hq
    simp [pow_two] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
    generalize U.1 0 0 = a at *
    generalize U.1 0 1 = b at *
    generalize U.1 1 0 = e at *
    generalize U.1 1 1 = f at *
    have hf : a = f := by
      have : (f : ℝ) - a = 0 := by linarith
      exact_mod_cast (sub_eq_zero.mp this).symm
    have hb : b = -e := by
      have : (b : ℝ) = -e := by linarith
      exact_mod_cast this
    subst hf hb
    by_cases he : e = 0
    · exact absurd (eval2_homogeneous_scaling_compatible_embedding_lifting he (by simp [he]) rfl) id
    · have : 1 ≤ e ^ 2 := by
        rcases lt_or_gt_of_ne he with h | h <;> nlinarith
      have : a ^ 2 ≤ 0 := by nlinarith
      have : a = 0 := by nlinarith
      subst this
      simp

end valuation_height_bounds_3
