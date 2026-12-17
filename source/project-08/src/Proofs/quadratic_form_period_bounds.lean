module
public import Proofs.sigma_four_lattice_decomp

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition

namespace linear_form_norm_bound

open Complex

private lemma quadratic_form_lower_bound_quadratic_form_period_bounds (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
  have h0 : 0 < a ^ 2 - |a * b| + b ^ 2 := by
    rw [abs_mul]
    rcases h with h | h
    · have := abs_pos.mpr h
      nlinarith [abs_nonneg b, sq_abs a, sq_abs b]
    · have := abs_pos.mpr h
      nlinarith [abs_nonneg a, sq_abs a, sq_abs b]
  omega

theorem period_ratio_bound_instance_quadratic_form_period_bounds : linear_form_norm_bound := by
  intro Λ l M w_measure ν₁ h_main_bound hl hτ h0 h1 hν
  obtain ⟨hle, hasFDeriv_re_of_hasDerivAt⟩ := h_main_bound
  set τ := Λ.ω₂ / Λ.ω₁ with tau_def_proof
  have hω : Λ.ω₁ ≠ 0 := by
    intro h
    have := Λ.indep.ne_zero 0
    simp [h] at this
  have hτ1 : 1 ≤ ‖τ‖ := by
    rw [tau_def_proof, norm_div, le_div_iff₀ (norm_pos_iff.mpr hω)]
    simpa using hle
  set x := τ.re
  set y := τ.im
  have hnorm : ‖τ‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hx : |x| ≤ 1 / 2 := hasFDeriv_re_of_hasDerivAt
  have hy2 : 3 / 4 ≤ y ^ 2 := by
    have : x ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x, sq_abs x]
    nlinarith
  have opaque_theorem_in_namespace_Y : |y| ≤ l := le_trans (Complex.abs_im_le_norm τ) hτ
  have boolean_component_weight : ‖(w_measure : ℂ) + ν₁ * τ‖ ^ 2 = (w_measure + ν₁ * x) ^ 2 + (ν₁ * y) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, intCast_re, mul_re, intCast_im, zero_mul, sub_zero, add_im, mul_im,
      zero_add]
    ring
  have group_convolution_form := quadratic_form_lower_bound_quadratic_form_period_bounds w_measure ν₁ hν
  have h_submodule_eq_pull : (1 : ℝ) ≤ (w_measure : ℝ) ^ 2 - |(w_measure : ℝ) * ν₁| + (ν₁ : ℝ) ^ 2 := by exact_mod_cast group_convolution_form
  have h_shift_degree_eq : -|(w_measure : ℝ) * ν₁| ≤ 2 * (w_measure * ν₁ * x) := by
    have : |2 * ((w_measure : ℝ) * ν₁ * x)| ≤ |(w_measure : ℝ) * ν₁| := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [abs_nonneg ((w_measure : ℝ) * ν₁)]
    linarith [neg_abs_le (2 * ((w_measure : ℝ) * ν₁ * x))]
  have hxy : 1 ≤ x ^ 2 + y ^ 2 := by nlinarith
  have hsq : 1 ≤ ‖(w_measure : ℂ) + ν₁ * τ‖ ^ 2 := by
    rw [boolean_component_weight]
    nlinarith [mul_le_mul_of_nonneg_left hxy (sq_nonneg (ν₁ : ℝ))]
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    nlinarith [norm_nonneg ((w_measure : ℂ) + ν₁ * τ)]
  · rw [boolean_component_weight]
    have omega1_relation : |(w_measure : ℝ)| ≤ M := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h0
    have hM1 : |(ν₁ : ℝ)| ≤ M := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h1
    have hA : |(w_measure : ℝ) + ν₁ * x| ≤ 3 / 2 * M := by
      calc |(w_measure : ℝ) + ν₁ * x| ≤ |(w_measure : ℝ)| + |(ν₁ : ℝ)| * |x| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ M + M * (1 / 2) := by gcongr
        _ = 3 / 2 * M := by ring
    have hA2 : ((w_measure : ℝ) + ν₁ * x) ^ 2 ≤ 9 / 4 * (M : ℝ) ^ 2 := by
      have := sq_abs ((w_measure : ℝ) + ν₁ * x)
      nlinarith [abs_nonneg ((w_measure : ℝ) + ν₁ * x)]
    have etale_lifting_3 : ((ν₁ : ℝ) * y) ^ 2 ≤ (M : ℝ) ^ 2 * y ^ 2 := by
      rw [mul_pow]
      have : (ν₁ : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hM1 2
      exact mul_le_mul_of_nonneg_right this (sq_nonneg y)
    have h_eval_pair : y ^ 2 ≤ l * |y| := by
      rw [← sq_abs]; nlinarith [abs_nonneg y]
    have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h_eval_pair hM2, mul_le_mul_of_nonneg_left hy2 hM2]

end linear_form_norm_bound

end valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition
