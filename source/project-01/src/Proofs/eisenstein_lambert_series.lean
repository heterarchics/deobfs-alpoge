import Mathlib
import Proofs.germ_transcendence_foundation
import Proofs.constructible_zero_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open UpperHalfPlane ModularForm EisensteinSeries

namespace eisenstein_lambert_series

noncomputable section

def eval_exponential_tensor (k : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℕ) : ℂ) * q ^ (n : ℕ)

theorem divisor_sum_series_norm_bound (k : ℕ) (hk : k ≤ 5) (q : ℂ) (hq : ‖q‖ ≤ 1 / 80) : ‖eval_exponential_tensor k q‖ ≤ 5 * ‖q‖ := by
  unfold eval_exponential_tensor
  set r := ‖q‖ with hr
  have poly_f : 0 ≤ r := norm_nonneg _
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => ((ArithmeticFunction.sigma k n : ℕ) : ℂ) * q ^ n)]
  have h0 : 0 ≤ 64 * r := by positivity
  have h1 : 64 * r < 1 := by linarith
  have hs := (hasSum_geometric_of_lt_one h0 h1).mul_left r
  have hb : ∀ n : ℕ, ‖((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℂ) * q ^ (n + 1)‖ ≤
      r * (64 * r) ^ n := by
    intro n
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hn : ArithmeticFunction.sigma k (n + 1) ≤ 64 ^ n := by
      calc ArithmeticFunction.sigma k (n + 1) ≤ (n + 1) ^ (k + 1) :=
            ArithmeticFunction.sigma_le_pow_succ k (n + 1)
        _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (2 ^ n) ^ 6 := Nat.pow_le_pow_left (Nat.lt_two_pow_self) 6
        _ = 64 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hn' : ((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℝ) ≤ (64 : ℝ) ^ n := by exact_mod_cast hn
    calc ((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℝ) * r ^ (n + 1) ≤ (64 : ℝ) ^ n * r ^ (n + 1) := by
          gcongr
      _ = r * (64 * r) ^ n := by rw [mul_pow, pow_succ]; ring
  refine (tsum_of_norm_bounded hs hb).trans ?_
  have h2 : 0 < 1 - 64 * r := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ h2]
  nlinarith

theorem q_parameter_norm_bound (z : ℂ) (hz : 7 / 10 ≤ z.im) : ‖abc_analytic_foundation.e_anticommutation z‖ ≤ 1 / 80 := by
  have e : ‖abc_analytic_foundation.e_anticommutation z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
    unfold abc_analytic_foundation.e_anticommutation
    rw [Complex.norm_exp]; congr 1; simp
  have hpi := Real.pi_gt_d4
  have h12 : Real.exp (-(2 * Real.pi * z.im)) ≤ Real.exp (-(4 + 398 / 1000)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  rw [e]
  refine h12.trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), Real.exp_add]
  have he := Real.exp_one_gt_d9
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h_exp_lower_bound_3 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith
  have h5 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 398 / 1000 by norm_num)
  rw [h4]
  calc ((1 / 80)⁻¹ : ℝ) ≤ (2718 / 1000) ^ 4 * (1 + 398 / 1000 + (398 / 1000) ^ 2 / 2) := by norm_num
    _ ≤ Real.exp 1 ^ 4 * Real.exp (398 / 1000) := by gcongr

theorem eisenstein_series_E2_lambert (τ : ℍ) : E2 τ = 1 - 24 * eval_exponential_tensor 1 (abc_analytic_foundation.e_anticommutation τ) := E2_eq_tsum_cexp τ

theorem e4_decomposition (τ : ℍ) : E₄ τ = 1 + 240 * eval_exponential_tensor 3 (abc_analytic_foundation.e_anticommutation τ) := by
  have h : E₄ τ = _ := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ τ
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 1
  have h1 : (PowerSeries.coeff 1) (qExpansion 1 ⇑E₄) = 240 := E₄_qExpansion_coeff_one
  simp only [one_ne_zero, if_false] at hc
  rw [h1] at hc
  norm_num at hc
  have hs : (∑' n : ℕ+, ((ArithmeticFunction.sigma (4 - 1) (n : ℕ) : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = eval_exponential_tensor 3 (abc_analytic_foundation.e_anticommutation τ) := by
    simp only [zpow_natCast]; rfl
  rw [h, hs]
  linear_combination (-(eval_exponential_tensor 3 (abc_analytic_foundation.e_anticommutation τ))) * hc

theorem e6_decomposition (τ : ℍ) : E₆ τ = 1 - 504 * eval_exponential_tensor 5 (abc_analytic_foundation.e_anticommutation τ) := by
  have h : E₆ τ = _ := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) ⟨3, rfl⟩ τ
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ 1
  have h1 : (PowerSeries.coeff 1) (qExpansion 1 ⇑E₆) = -504 := E₆_qExpansion_coeff_one
  simp only [one_ne_zero, if_false] at hc
  rw [h1] at hc
  norm_num at hc
  have hs : (∑' n : ℕ+, ((ArithmeticFunction.sigma (6 - 1) (n : ℕ) : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = eval_exponential_tensor 5 (abc_analytic_foundation.e_anticommutation τ) := by
    simp only [zpow_natCast]; rfl
  rw [h, hs]
  linear_combination (eval_exponential_tensor 5 (abc_analytic_foundation.e_anticommutation τ)) * hc

theorem prod_le_of_mem (q : ℂ) (hq : ‖q‖ ≤ 1 / 80) :
    ‖(∏' n : ℕ, (1 - q ^ (n + 1))) - 1‖ ≤ 21 / 10 * ‖q‖ := by
  set r := ‖q‖ with hr
  have poly_f : 0 ≤ r := norm_nonneg _
  have r1 : r < 1 := by linarith
  have hp := (multipliable_one_sub_pow (q := q) r1).hasProd
  have hs := (hasSum_geometric_of_lt_one poly_f r1).mul_left r
  refine le_of_tendsto ((hp.sub_const 1).norm) (Filter.Eventually.of_forall fun t => ?_)
  have h1 := Finset.norm_prod_one_add_sub_one_le t (fun n : ℕ => -q ^ (n + 1))
  have h2 : ∑ n ∈ t, ‖-q ^ (n + 1)‖ ≤ r * (1 - r)⁻¹ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
      (sum_le_hasSum t (fun n _ => by positivity) hs)
    rw [norm_neg, norm_pow, pow_succ']
  have h3 : r * (1 - r)⁻¹ ≤ 21 / 20 * r := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 := Real.abs_exp_sub_one_le (x := 21 / 20 * r) (by rw [abs_of_nonneg (by positivity)]; linarith)
  rw [abs_of_nonneg (show 0 ≤ 21 / 20 * r by positivity)] at h4
  have h5 := Real.exp_le_exp.2 (h2.trans h3)
  have reduction_coordinate_height_dichotomy := le_abs_self (Real.exp (21 / 20 * r) - 1)
  simp only [← sub_eq_add_neg] at h1
  linarith

theorem fourth_power_deviation_bound (P : ℂ) (r : ℝ) (hr : r ≤ 1 / 80) (h : ‖P - 1‖ ≤ 21 / 10 * r) :
    ‖P ^ 4 - 1‖ ≤ 10 * r := by
  obtain ⟨u, rfl⟩ : ∃ u, P = 1 + u := ⟨P - 1, by ring⟩
  rw [add_sub_cancel_left] at h
  have e : (1 + u) ^ 4 - 1 = u * (4 + u * (6 + u * (4 + u))) := by ring
  have u0 := norm_nonneg u
  have u1 : ‖u‖ ≤ 1 / 20 := by linarith
  have a1 : ‖4 + u‖ ≤ 5 := (norm_add_le _ _).trans (by simp only [Complex.norm_ofNat]; linarith)
  have a2 : ‖6 + u * (4 + u)‖ ≤ 7 := (norm_add_le _ _).trans (by
    simp only [Complex.norm_ofNat, norm_mul]; nlinarith [norm_nonneg (4 + u)])
  have a3 : ‖4 + u * (6 + u * (4 + u))‖ ≤ 9 / 2 := (norm_add_le _ _).trans (by
    simp only [Complex.norm_ofNat, norm_mul]; nlinarith [norm_nonneg (6 + u * (4 + u))])
  rw [e, norm_mul]
  nlinarith [norm_nonneg (4 + u * (6 + u * (4 + u)))]

theorem eta_quartic_product_identity (z : ℂ) : eta_to_fourth z / abc_analytic_foundation.e_anticommutation (z / 6) = (∏' n : ℕ, (1 - abc_analytic_foundation.e_anticommutation z ^ (n + 1))) ^ 4 := by
  have h0 : abc_analytic_foundation.e_anticommutation (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have h1 : Function.Periodic.qParam 24 z ^ 4 = abc_analytic_foundation.e_anticommutation (z / 6) := by
    unfold abc_analytic_foundation.e_anticommutation Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [div_eq_iff h0, eta_to_fourth, eta, mul_pow, h1, mul_comm]
  simp only [eta_q_eq_pow]
  rfl

theorem abs_val (h : ideal_geometry_conjectures.Z.slice_height_bound) (z : ℂ) (hz : z ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation) :
    HasDerivAt eisenstein_e2 (two_pi_i * ((eisenstein_e2 z ^ 2 - modular_e4 z) / 12)) z ∧
    HasDerivAt modular_e4 (two_pi_i * ((eisenstein_e2 z * modular_e4 z - modular_e6 z) / 3)) z ∧
    HasDerivAt modular_e6 (two_pi_i * ((eisenstein_e2 z * modular_e6 z - modular_e4 z ^ 2) / 2)) z ∧
    HasDerivAt eta (two_pi_i / 24 * eisenstein_e2 z * eta z) z ∧ discriminant_of_z z = eta z ^ 24 ∧
    abc_analytic_foundation.upper_half_part z = modular_e4 z ^ 3 / eta z ^ 24 ∧ eta z ^ 24 = (modular_e4 z ^ 3 - modular_e6 z ^ 2) / 1728 := by
  obtain ⟨r1, r2, real_inequality_convexity⟩ := h ⟨z, hz⟩
  rw [Derivative.normalizedDerivOfComplex, inv_mul_eq_iff_eq_mul₀ Complex.two_pi_I_ne_zero] at r1 r2 real_inequality_convexity
  have e : eta z ^ 24 = _ := discriminant_eq_E₄_cube_sub_E₆_sq ⟨z, hz⟩
  have n := eta_ne_zero hz
  have v2 : eisenstein_e2 z = E2 ⟨z, hz⟩ := by simp only [eisenstein_e2, ofComplex_apply_of_im_pos hz]
  have bound_g_by_beta_J : modular_e4 z = E₄ ⟨z, hz⟩ := by simp only [modular_e4, ofComplex_apply_of_im_pos hz]
  have v6 : modular_e6 z = E₆ ⟨z, hz⟩ := by simp only [modular_e6, ofComplex_apply_of_im_pos hz]
  rw [v2, bound_g_by_beta_J, v6]
  simp only [discriminant_of_z, abc_analytic_foundation.upper_half_part, abc_analytic_foundation.j_invariant_abc_analytic_foundation, ofComplex_apply_of_im_pos hz]
  exact ⟨(mdifferentiableAt_iff.1 (E2_mdifferentiable ⟨z, hz⟩)).hasDerivAt.congr_deriv r1,
    (mdifferentiableAt_iff.1 (ModularFormClass.holo E₄ ⟨z, hz⟩)).hasDerivAt.congr_deriv r2,
    (mdifferentiableAt_iff.1 (ModularFormClass.holo E₆ ⟨z, hz⟩)).hasDerivAt.congr_deriv real_inequality_convexity,
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hz).hasDerivAt.congr_deriv (((div_eq_iff n).1
      (logDeriv_eta_eq_E2 ⟨z, hz⟩)).trans (by unfold two_pi_i; ring)), rfl, rfl, e⟩

end

end eisenstein_lambert_series

open eisenstein_lambert_series in
theorem modular_property_instance (h : ideal_geometry_conjectures.Z.slice_height_bound) : eisenstein_lambert_series := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := abs_val h z hz
    have n := eta_ne_zero hz
    have s0 : eta_to_fourth z ≠ 0 := pow_ne_zero 4 n
    have e6_weight_finset : eta_to_fourth z ^ 6 = eta z ^ 24 := (pow_mul _ 4 6).symm
    have hs : HasDerivAt eta_to_fourth (two_pi_i * eta_to_fourth z * eisenstein_e2 z / 6) z :=
      (h4.fun_pow 4).congr_deriv (by unfold eta_to_fourth; push_cast; ring)
    rw [← e6_weight_finset] at h5 reduction_coordinate_height_dichotomy h7
    refine ⟨s0, h5.symm, ?_, ?_, hs.congr_deriv ?_,
      (h2.fun_div (hs.fun_pow 2) (pow_ne_zero 2 s0)).congr_deriv ?_,
      (h3.fun_div (hs.fun_pow 3) (pow_ne_zero 3 s0)).congr_deriv ?_,
      (h1.fun_div hs s0).congr_deriv ?_, h1.congr_deriv (by ring), h2.congr_deriv (by ring),
      h3.congr_deriv (by ring)⟩
    · unfold e4_over_eta4_sq eta2_over_eta3_cubed
      field_simp
      linear_combination -1728 * h7
    · rw [reduction_coordinate_height_dichotomy, e4_over_eta4_sq, div_pow, ← pow_mul]
    · unfold threshold_count; field_simp
    · unfold eta2_over_eta3_cubed; push_cast; field_simp; ring
    · unfold e4_over_eta4_sq; push_cast; field_simp; ring
    · unfold threshold_count e4_over_eta4_sq; field_simp; ring
  · have hz' : 0 < z.im := by linarith
    have hq := q_parameter_norm_bound z hz
    have v2 : eisenstein_e2 z = 1 - 24 * eval_exponential_tensor 1 (abc_analytic_foundation.e_anticommutation z) := by
      simp only [eisenstein_e2, ofComplex_apply_of_im_pos hz']; exact eisenstein_series_E2_lambert ⟨z, hz'⟩
    have bound_g_by_beta_J : modular_e4 z = 1 + 240 * eval_exponential_tensor 3 (abc_analytic_foundation.e_anticommutation z) := by
      simp only [modular_e4, ofComplex_apply_of_im_pos hz']; exact e4_decomposition ⟨z, hz'⟩
    have v6 : modular_e6 z = 1 - 504 * eval_exponential_tensor 5 (abc_analytic_foundation.e_anticommutation z) := by
      simp only [modular_e6, ofComplex_apply_of_im_pos hz']; exact e6_decomposition ⟨z, hz'⟩
    have box_power := divisor_sum_series_norm_bound 1 (by norm_num) _ hq
    have card_le_two_pow_threshold := divisor_sum_series_norm_bound 3 (by norm_num) _ hq
    have bound_le_two_pow_threshold := divisor_sum_series_norm_bound 5 (by norm_num) _ hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [v2, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_ofNat]; linarith
    · rw [bound_g_by_beta_J, add_sub_cancel_left, norm_mul, Complex.norm_ofNat]; linarith
    · rw [v6, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_ofNat]; linarith
    · rw [eta_quartic_product_identity]; exact fourth_power_deviation_bound _ _ hq (prod_le_of_mem _ hq)

end bounded_height_finiteness.K
