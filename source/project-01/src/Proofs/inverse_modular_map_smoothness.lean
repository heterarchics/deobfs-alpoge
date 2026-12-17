import Mathlib
import Proofs.modular_form_norm_estimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

namespace strip_domain_existence

open s_unit_equation_bound

theorem product_of_two_functions_nonvanishing_upper_half_plane (h0 : eisenstein_lambert_series) {z : ℂ} (h : 12 ≤ z.im) : weighted_root_sum z ≠ 0 := by
  intro e
  have := product_close_to_one h0 h
  rw [e, zero_sub, norm_neg, norm_one] at this
  norm_num at this

theorem inj (h0 : eisenstein_lambert_series) {z w : ℂ} (hz : 12 < z.im) (hw : 12 < w.im) (hr : |z.re - w.re| < 2)
    (e : e4_over_eta4_sq z = e4_over_eta4_sq w) : z = w := by
  have cS : Convex ℝ {c : ℂ | 12 < c.im} := convex_halfSpace_im_gt 12
  have mean_value_inequality_bound : ‖weighted_root_sum w - weighted_root_sum z‖ ≤ 1 / 10 ^ 20 * ‖w - z‖ :=
    cS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun c => two_pi_i / 3 * abc_analytic_foundation.e_anticommutation (c / 6) ^ 2 * (e4_over_eta4_sq c - eta_to_fourth c * eta2_over_eta3_cubed c))
      (fun c hc => (derivative_of_eta_fourth_product_on_upper_half_plane h0 (show 0 < c.im by have : 12 < c.im := hc; linarith)).hasDerivWithinAt)
      (fun c hc => derivative_small_bound h0 (le_of_lt hc)) hz hw
  have primrec_list_int_get := product_close_to_one h0 hz.le
  have power_sum_product_bound := product_close_to_one h0 hw.le
  have nonvanishing_upper := product_of_two_functions_nonvanishing_upper_half_plane h0 hz.le
  have diag_zero_eq_one := product_of_two_functions_nonvanishing_upper_half_plane h0 hw.le
  have g_at_base : e4_over_eta4_sq z ≠ 0 := by
    intro k
    apply nonvanishing_upper
    simp [weighted_root_sum, k]
  have x1 : ∀ c, abc_analytic_foundation.e_anticommutation (c / 6) ^ 2 = Complex.exp (two_pi_i * c / 3) := fun c => by
    show Complex.exp (2 * Real.pi * Complex.I * (c / 6)) ^ 2 = Complex.exp (two_pi_i * c / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [two_pi_i]
    push_cast
    ring
  have key : Complex.exp (two_pi_i * (w - z) / 3) = weighted_root_sum w / weighted_root_sum z := by
    rw [show two_pi_i * (w - z) / 3 = two_pi_i * w / 3 - two_pi_i * z / 3 by ring, Complex.exp_sub, ← x1, ← x1]
    simp only [weighted_root_sum]
    rw [← e, mul_div_mul_left _ _ g_at_base]
  have norm_lower_bound_2 : (99 / 100 : ℝ) ≤ ‖weighted_root_sum z‖ := by linarith [one_minus_le_norm_of_norm_sub_one_le primrec_list_int_get]
  set η := weighted_root_sum w / weighted_root_sum z - 1 with hη
  have eta_ratio_identity : η = (weighted_root_sum w - weighted_root_sum z) / weighted_root_sum z := by rw [hη]; field_simp
  have h_eta_ne_one : ‖η‖ ≤ 1 / 2 := by
    rw [eta_ratio_identity, norm_div, div_le_iff₀ (by linarith)]
    have := norm_sub_le (weighted_root_sum w - 1) (weighted_root_sum z - 1)
    rw [show weighted_root_sum w - 1 - (weighted_root_sum z - 1) = weighted_root_sum w - weighted_root_sum z by ring] at this
    linarith
  have choose_property_2 : ‖η‖ ≤ 2 / 10 ^ 20 * ‖w - z‖ := by
    rw [eta_ratio_identity, norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - z)]
  have ratio_le_sum_cross : ‖Complex.log (1 + η)‖ ≤ 3 / 2 * ‖η‖ := Complex.norm_log_one_add_half_le_self h_eta_ne_one
  have ev : Complex.exp (Complex.log (1 + η)) = 1 + η := Complex.exp_log (by
    rw [hη, add_sub_cancel]; exact div_ne_zero diag_zero_eq_one nonvanishing_upper)
  have exists_derivative_operator : Complex.exp (two_pi_i * (w - z) / 3) = Complex.exp (Complex.log (1 + η)) := by
    rw [key, ev, hη]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 exists_derivative_operator
  set v := Complex.log (1 + η)
  have imaginary_part_real_matrix_bilinear : (two_pi_i * (w - z) / 3).im = 2 * Real.pi * (w.re - z.re) / 3 := by
    simp [two_pi_i]
    try ring
  have h_im_eq_2 : (v + n * (2 * Real.pi * Complex.I)).im = v.im + 2 * Real.pi * n := by
    simp
    try ring
  have h1 : 2 * Real.pi * (w.re - z.re) / 3 = v.im + 2 * Real.pi * n := by rw [← imaginary_part_real_matrix_bilinear, ← h_im_eq_2, hn]
  have im_bound_2 : |v.im| ≤ 3 / 4 := (Complex.abs_im_le_norm v).trans (by linarith)
  have main_composite_result_height_bounds := Real.pi_gt_three
  have nat_index_eq : |(n : ℝ) - (w.re - z.re) / 3| ≤ 1 / 8 := by
    have a : |2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3)| ≤ 3 / 4 := by
      rw [show 2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3) = -v.im by linarith, abs_neg]
      exact im_bound_2
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at a
    nlinarith [abs_nonneg ((n : ℝ) - (w.re - z.re) / 3)]
  have a1 := abs_le.1 nat_index_eq
  have a2 := abs_lt.1 hr
  have n1 : (n : ℝ) < 1 := by linarith
  have real_combined_power_bound : (-1 : ℝ) < n := by linarith
  have n0 : n = 0 := by
    have : n < 1 := by exact_mod_cast n1
    have : -1 < n := by exact_mod_cast real_combined_power_bound
    omega
  rw [n0, Int.cast_zero, zero_mul, add_zero] at hn
  have u1 : ‖two_pi_i * (w - z) / 3‖ = ‖two_pi_i‖ / 3 * ‖w - z‖ := by
    rw [norm_div, norm_mul]
    simp only [Complex.norm_ofNat]
    ring
  have primrec_snd_unpair : 2 * ‖w - z‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by
    have := norm_of_pi_lower_bound
    have b : ‖two_pi_i * (w - z) / 3‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by rw [hn]; linarith
    rw [u1] at b
    nlinarith [norm_nonneg (w - z)]
  have : ‖w - z‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (w - z)]) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

def epsilon_M (z : ℂ) : ℂ := (e4_over_eta4_sq z)⁻¹

theorem inverse_modular_map_has_deriv (h0 : eisenstein_lambert_series) {z : ℂ} (hz : z ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation) (hn : e4_over_eta4_sq z ≠ 0) :
    HasDerivAt epsilon_M (two_pi_i * eta_to_fourth z * (eta2_over_eta3_cubed z * epsilon_M z * epsilon_M z / 3)) z := by
  have k := (h0.1 z hz).2.2.2.2.2.1.inv hn
  refine k.congr_deriv ?_
  simp only [epsilon_M]
  field_simp
  try ring

theorem inverse_modular_map_smooth (h0 : eisenstein_lambert_series) (hd : main_inductive_statement_lift_frame_transfer) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation) (hi : InjOn e4_over_eta4_sq U)
    (hn2 : ∀ z ∈ U, e4_over_eta4_sq z ≠ 0) (hn3 : ∀ z ∈ U, eta2_over_eta3_cubed z ≠ 0) : exterior_clifford_module_structure ((mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) 9 := by
  have P := domain_satisfies_smoothness_condition_at_level_5 h0 hd hU hs (Or.inl ⟨hi, hn3⟩)
  have eval_composed_with_w_is_zero : ∀ z ∈ U, HasDerivAt epsilon_M (two_pi_i * eta_to_fourth z * (eta2_over_eta3_cubed z * epsilon_M z * epsilon_M z / 3)) z :=
    fun z hz => inverse_modular_map_has_deriv h0 (hs hz) (hn2 z hz)
  have shifted_arg_diff_on : DifferentiableOn ℂ epsilon_M U := fun z hz => (eval_composed_with_w_is_zero z hz).differentiableAt.differentiableWithinAt
  have transfer_to_adjoin : (mk_domain_with_re_im U).G ⊆ ((mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M).G := fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, hermitian_complex_structure (mk_domain_with_re_im U) d f → hermitian_complex_structure ((mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) d f :=
    fun hf => s_unit_equation_bound.up (C := mk_domain_with_re_im U) (D := (mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) subset_rfl transfer_to_adjoin hf
  have primrec_list_int_get : weakly_constructible ((mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) 1 epsilon_M := complex_majorant_iff_re_im.2 ⟨hermitian_complex_structure.gen (mem_insert _ _),
    hermitian_complex_structure.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  have weakly_constructible_eta : weakly_constructible ((mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) 1 eta2_over_eta3_cubed := fun l => u (main_composite_result_height_bounds U l)
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, fun g hg => transfer_to_adjoin hg⟩
  · rintro g (rfl | rfl | hg)
    exacts [complex_diff_implies_cont_diff_one_re hU shifted_arg_diff_on, complex_diff_implies_cont_diff_one_im hU shifted_arg_diff_on, P.smooth.2 g hg]
  · have x1 := complex_majorant_re_im_in_G (C := mk_domain_with_re_im U) (f := e4_over_eta4_sq) (by simp [mk_domain_with_re_im]) (by simp [mk_domain_with_re_im])
    exact (hd.2.2 (mk_domain_with_re_im U) 5 2 P.smooth P.base).2.1 epsilon_M (fun p => e4_over_eta4_sq p.1 * p.2 - 1) (complex_diff_implies_cont_diff_one hU shifted_arg_diff_on)
      (complex_majorant_sub (complex_majorant_mul x1 complex_majorant_snd) (complex_majorant_const 2 1)) fun z hz => ⟨by simp [epsilon_M, hn2 z hz], e4_over_eta4_sq z, hn2 z hz,
        ((hasDerivAt_id (epsilon_M z)).const_mul (e4_over_eta4_sq z) |>.sub_const 1).congr_deriv (by simp)⟩
  · have a := real_fderiv_of_complex_deriv_condition (D := (mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) (α := 3) (fun z hz => ⟨(h0.1 z (hs hz)).1, eval_composed_with_w_is_zero z hz⟩)
      (complex_majorant_congr (fun z => by ring) (complex_majorant_mono (le_refl 3) (complex_majorant_mul (complex_majorant_mul (complex_majorant_mul weakly_constructible_eta primrec_list_int_get) primrec_list_int_get) (complex_majorant_const 0 (1 / 3)))))
    rintro g (rfl | rfl | hg) e
    exacts [(a e).1, (a e).2, u (P.fr g hg e)]

end strip_domain_existence

end

end bounded_height_finiteness.K
