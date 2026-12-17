import Mathlib
import Proofs.inverse_modular_map_smoothness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

namespace strip_domain_existence

open s_unit_equation_bound

theorem fderiv_re_product_conjugate {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).re) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).re := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.reCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).re) =
      ⇑Complex.reCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem fderiv_im_product_conjugate {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).im) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).im := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.imCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).im) =
      ⇑Complex.imCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem imag_part_lower_bound {g c d e : ℂ} (alg_elem_in_bot_over_alg_closed : g * c = 1) :
    2 * |(d * e * c).im| ≤ |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).re| +
      |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).im| := by
  set X := d * e * c
  have k : g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e) =
      g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X) := by
    simp only [X, map_mul, map_neg, map_pow]
    linear_combination (-((starRingEnd ℂ) c * d * e)) * alg_elem_in_bot_over_alg_closed
  have n1 : ‖g‖ * ‖c‖ = 1 := by rw [← norm_mul, alg_elem_in_bot_over_alg_closed, norm_one]
  have real_combined_power_bound : ‖g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X)‖ = 2 * |X.im| := by
    rw [norm_mul, norm_mul, Complex.norm_conj, n1, one_mul, Complex.sub_conj, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  rw [k, ← real_combined_power_bound]
  exact Complex.norm_le_abs_re_add_abs_im _

theorem real_part_identity {c d e : ℂ} :
    (c * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (-(d * c ^ 2) * e)).re =
      -2 * ‖c‖ ^ 2 * (d * e * c).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, pow_two]
  ring

theorem moller_column_decomposition (h0 : eisenstein_lambert_series) (a : ℂ) {z : ℂ} (hz : z ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation) (hn : e4_over_eta4_sq z ≠ 0) :
    HasDerivAt (fun w => (w - a) * eta_to_fourth w * (epsilon_M w * epsilon_M w))
      (eta_to_fourth z * epsilon_M z ^ 2 * (1 + (z - a) * two_pi_i * (eisenstein_e2 z / 6 + 2 / 3 * (modular_e6 z / modular_e4 z)))) z := by
  obtain ⟨s0, -, -, -, snd_equivariant_maps_and_constructible_functions_2, -, -, -⟩ := h0.1 z hz
  have eval_composed_with_w_is_zero := inverse_modular_map_has_deriv h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul snd_equivariant_maps_and_constructible_functions_2).fun_mul (eval_composed_with_w_is_zero.fun_mul eval_composed_with_w_is_zero)
  refine k.congr_deriv ?_
  have q0 : modular_e4 z ≠ 0 := by
    intro q
    apply hn
    simp [e4_over_eta4_sq, q]
  simp only [epsilon_M, e4_over_eta4_sq, eta2_over_eta3_cubed, threshold_count]
  field_simp
  ring

theorem modular_difference_expression_derivative (h0 : eisenstein_lambert_series) (a : ℂ) {z : ℂ} (hz : z ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation) (hn : e4_over_eta4_sq z ≠ 0) :
    HasDerivAt (fun w => (w - a) * eta_to_fourth w * (threshold_count w - eta2_over_eta3_cubed w * epsilon_M w))
      (eta_to_fourth z * (threshold_count z - eta2_over_eta3_cubed z * epsilon_M z) + (z - a) * two_pi_i * eta_to_fourth z ^ 2 *
        ((threshold_count z - eta2_over_eta3_cubed z * epsilon_M z) ^ 2 / 12 + 720 * epsilon_M z ^ 2)) z := by
  obtain ⟨s0, -, torus_element_in_commutator, -, snd_equivariant_maps_and_constructible_functions_2, -, d3, height_data_distance, -⟩ := h0.1 z hz
  have eval_composed_with_w_is_zero := inverse_modular_map_has_deriv h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul snd_equivariant_maps_and_constructible_functions_2).fun_mul (height_data_distance.fun_sub (d3.fun_mul eval_composed_with_w_is_zero))
  refine k.congr_deriv ?_
  have hc : e4_over_eta4_sq z * epsilon_M z = 1 := mul_inv_cancel₀ hn
  linear_combination ((z - a) * two_pi_i * eta_to_fourth z ^ 2 * e4_over_eta4_sq z * (-1 / 3 - 5 * (e4_over_eta4_sq z * epsilon_M z - 1) / 12)) * hc +
    ((z - a) * two_pi_i * eta_to_fourth z ^ 2 * (5 / 12) * epsilon_M z ^ 2) * torus_element_in_commutator

end strip_domain_existence

end

end bounded_height_finiteness.K
