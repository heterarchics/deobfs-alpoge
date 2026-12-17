module

public import Proofs.dirichlet_series_error_kernel
public import Proofs.complex_rational_integral
public import Proofs.complex_kernel_decay_bounds

@[expose] public section

namespace spectral_character_approximation

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem analytic_input_data.dirichlet_integral_identity (D : analytic_input_data sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    1 / (2 * Real.pi) * ∫ t : ℝ, D.dirichlet_series_error_term σ ξ h (2 + t * I) =
      finite_difference_integral_kernel ξ h 1 / Fintype.card G +
        1 / (2 * Real.pi) * ∫ t : ℝ, D.dirichlet_series_error_term σ ξ h (3 / 5 + t * I) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set c : ℂ := finite_difference_integral_kernel ξ h 1 / Fintype.card G with hc
  have existence_special_eigenvector : ∀ s : ℂ, s ≠ 1 → s + 1 ≠ 0 → D.dirichlet_series_error_term σ ξ h s =
      complex_kernel_decay_bounds.auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h s + c * ((2 : ℂ) / ((s - 1) * (s + 1))) := by
    intro s hs1 pfaffian_as_determinant_of_submatrix
    have h_s1_ne_zero : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    unfold analytic_input_data.dirichlet_series_error_term complex_kernel_decay_bounds.auxiliary_complex_function_complex_kernel_decay_bounds
    rw [dslope_of_ne _ hs1, slope_def_field]
    rw [hc]
    norm_num
    field_simp
    ring
  have has_deriv_at_smul_single : ∀ x : ℝ, x ≠ 1 → x ≠ -1 → ∀ t : ℝ, D.dirichlet_series_error_term σ ξ h (x + t * I) =
      complex_kernel_decay_bounds.auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h (x + t * I) + c * ((2 : ℂ) / ((x + t * I - 1) * (x + t * I + 1))) := by
    intro x hx1 hx2 t
    refine existence_special_eigenvector _ (fun e => hx1 ?_) (fun e => hx2 ?_)
    · have := congrArg Complex.re e
      simpa using this
    · have := congrArg Complex.re e
      simp at this
      linarith
  obtain ⟨hM2, h_integral_diff, hM⟩ := complex_kernel_decay_bounds.specific_integral_difference_equals_one
  obtain ⟨h_coeff_vanishes_2, h_kernel_decay, hH⟩ := complex_kernel_decay_bounds.integrable_and_equal_vertical_line_integrals D σ hξ hh
  have e2 : ∫ t : ℝ, D.dirichlet_series_error_term σ ξ h (2 + t * I) =
      (∫ t : ℝ, complex_kernel_decay_bounds.auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h (2 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((2 + t * I - 1) * (2 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add h_coeff_vanishes_2 (hM2.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := has_deriv_at_smul_single 2 (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  have h_pow_split_6 : ∫ t : ℝ, D.dirichlet_series_error_term σ ξ h (3 / 5 + t * I) =
      (∫ t : ℝ, complex_kernel_decay_bounds.auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h (3 / 5 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((3 / 5 + t * I - 1) * (3 / 5 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add h_kernel_decay (h_integral_diff.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := has_deriv_at_smul_single (3 / 5) (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  rw [e2, h_pow_split_6, hH]
  linear_combination c * hM

end spectral_character_approximation
