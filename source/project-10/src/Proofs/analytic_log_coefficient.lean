module
public import Proofs.modular_independence

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace analytic_coefficient_inequality
open Metric in
theorem analytic_function_coefficient_bound {G : ℂ → ℂ} {r S : ℝ} {e : ℕ} (hr : 0 < r) (hG : AnalyticOnNhd ℂ G (closedBall 0 r))
    (hS : ∀ q : ℂ, ‖q‖ ≤ r → ‖q ^ e * G q‖ ≤ S) {w : ℂ} (hw : ‖w‖ ≤ r) : ‖G w‖ ≤ S / r ^ e := by
  have hd : DiffContOnCl ℂ G (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hr.ne']
    exact hG.differentiableOn
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun z hz => ?_) ?_
  · rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at hz
    have := hS z hz.le
    rw [norm_mul, norm_pow, hz] at this
    rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [closure_ball 0 hr.ne']
    simpa using hw

open Metric in
theorem log_jensen_inequality {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hG : AnalyticOnNhd ℂ G (closedBall 0 r))
    (h0 : G 0 ≠ 0) : Real.log ‖G 0‖ ≤ circleAverage (fun z => Real.log ‖G z‖) 0 r := by
  have hG' : AnalyticOnNhd ℂ G (closedBall 0 |r|) := by rwa [abs_of_pos hr]
  rw [hG'.circleAverage_log_norm hr.ne' h0, le_add_iff_nonneg_left]
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ closedBall (0 : ℂ) |r|
  · apply mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hG' u)
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · apply Real.log_nonneg
      rw [mem_closedBall_zero_iff, abs_of_pos hr] at hu
      rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.2 hu0)]
      exact hu
  · simp [hu]

theorem circle_map_qparam_identity (Y θ : ℝ) :
    circleMap 0 (exp (-2 * π * Y)) θ =
      Function.Periodic.qParam 1 (((θ / (2 * π) : ℝ) : ℂ) + Y * Complex.I) := by
  rw [circleMap, Function.Periodic.qParam, zero_add, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem im_of_smul_eq_div_norm_sq (M : ℕ) (τ : ℍ) :
    (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ).im = τ.im / ((M * τ.re + 1) ^ 2 + (M * τ.im) ^ 2) := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  simp [lower_unipotent_matrix_valuation_height_bounds_5_3, Complex.normSq_apply]
  ring

theorem log_coefficient_bound_modular {M e : ℕ} {Y S K : ℝ} {G : ℂ → ℂ} (hM : 1 ≤ M) (hY : 0 < Y)
    (m_sum_le_y : Y ≤ 1 / (4 * (M : ℝ) ^ 2)) (hK : 1 ≤ K) (h_u_pos : 0 < S)
    (hmax : ∀ w : ℂ, ‖w‖ ≤ exp (-2 * π * Y) → ‖G w‖ ≤ S / exp (-2 * π * Y) ^ e)
    {τ : ℍ} (hτ : τ.im = Y) (h_intro_b : |M * τ.re + 1| ≤ M * Y)
    (hdom : ‖Function.Periodic.qParam 1 τ ^ e * G (Function.Periodic.qParam 1 τ)‖ ≤
        K * ‖Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ) ^ e *
          G (Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ))‖)
    (kernel_nonzero : G (Function.Periodic.qParam 1 τ) ≠ 0) :
    Real.log ‖G (Function.Periodic.qParam 1 τ)‖ ≤
      Real.log K + Real.log S + 4 * π * e * Y - π * e / ((M : ℝ) ^ 2 * Y) := by
  set r := exp (-2 * π * Y) with hr
  set q := Function.Periodic.qParam 1 (τ : ℂ)
  set q' := Function.Periodic.qParam 1 ((lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ) : ℂ)
  have m_pos_x : (0 : ℝ) < M := by exact_mod_cast hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hq : ‖q‖ = r := by simp [q, Function.Periodic.norm_qParam, hτ, hr]
  have hden : (M * τ.re + 1) ^ 2 + (M * τ.im) ^ 2 ≤ 2 * (M : ℝ) ^ 2 * Y ^ 2 := by
    have := sq_le_sq' (abs_le.1 h_intro_b).1 (abs_le.1 h_intro_b).2
    rw [hτ]; nlinarith
  have finrank_pos_2 : 0 < (M * τ.re + 1) ^ 2 + (M * τ.im) ^ 2 := by rw [hτ]; positivity
  have hasFDeriv_im_of_hasDerivAt : π / ((M : ℝ) ^ 2 * Y) ≤ 2 * π * (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ).im := by
    rw [im_of_smul_eq_div_norm_sq, hτ, div_le_iff₀ (by positivity)]
    rw [hτ] at hden finrank_pos_2
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ finrank_pos_2]
    have := pi_pos
    nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ π)]
  have q_norm_bound : ‖q'‖ ≤ exp (-π / ((M : ℝ) ^ 2 * Y)) := by
    simp only [q', Function.Periodic.norm_qParam, div_one, coe_im]
    apply exp_le_exp.2
    rw [neg_div]
    linarith
  have hρr : exp (-π / ((M : ℝ) ^ 2 * Y)) ≤ r := by
    rw [hr]
    apply exp_le_exp.2
    have h4 : 4 * (M : ℝ) ^ 2 * Y ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at m_sum_le_y; linarith
    have h5 : 2 * π * Y ≤ π / ((M : ℝ) ^ 2 * Y) := by
      rw [le_div_iff₀ (by positivity)]
      have := pi_pos
      have h_r_bound_le_qy : Y ≤ 1 := by nlinarith
      have reduction_coordinate_height_dichotomy : 2 * (M : ℝ) ^ 2 * Y * Y ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_left h_r_bound_le_qy (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2 * Y)]
      nlinarith [mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (by positivity : (0 : ℝ) ≤ π)]
    rw [neg_div]
    linarith
  have h_norm_bound_11 : ‖G q'‖ ≤ S / r ^ e := hmax q' (q_norm_bound.trans hρr)
  have finrank_pos_4 : 0 < r := exp_pos _
  have h_g_bound : 0 < ‖G q‖ := norm_pos_iff.2 kernel_nonzero
  have key : ‖G q‖ ≤ K * (exp (-π / ((M : ℝ) ^ 2 * Y)) ^ e * S / r ^ e) / r ^ e := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hq] at hdom
    have h1 : ‖q'‖ ^ e * ‖G q'‖ ≤ exp (-π / ((M : ℝ) ^ 2 * Y)) ^ e * (S / r ^ e) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) q_norm_bound e) h_norm_bound_11 (norm_nonneg _) (by positivity)
    have h2 := (hdom.trans (mul_le_mul_of_nonneg_left h1 (by linarith)))
    rw [le_div_iff₀ (pow_pos finrank_pos_4 e)]
    calc ‖G q‖ * r ^ e = r ^ e * ‖G q‖ := mul_comm _ _
      _ ≤ _ := h2
      _ = _ := by ring
  have nonvanishing_log_representation := Real.log_le_log h_g_bound key
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_exp, hr, Real.log_exp] at nonvanishing_log_representation
  have : (e : ℝ) * (-π / ((M : ℝ) ^ 2 * Y)) = -(π * e / ((M : ℝ) ^ 2 * Y)) := by ring
  linarith

end analytic_coefficient_inequality

theorem main_result_60 : analytic_coefficient_inequality := by
  intro M e Y S K G hM hY m_sum_le_y hK hG h_min_spec hS hdom
  set r := exp (-2 * π * Y) with hr
  have finrank_pos_4 : 0 < r := exp_pos _
  have hmax : ∀ w : ℂ, ‖w‖ ≤ r → ‖G w‖ ≤ S / r ^ e := fun w hw => analytic_coefficient_inequality.analytic_function_coefficient_bound finrank_pos_4 hG hS hw
  have h_u_pos : 0 < S := by
    have h := h_min_spec.trans (hmax 0 (by simp [finrank_pos_4.le]))
    rw [le_div_iff₀ (pow_pos finrank_pos_4 e), one_mul] at h
    exact lt_of_lt_of_le (pow_pos finrank_pos_4 e) h
  have m_pos_x : (0 : ℝ) < M := by exact_mod_cast hM
  have g_zero_ne_zero : G 0 ≠ 0 := norm_pos_iff.1 (by linarith)
  set log_expr := Real.log K + Real.log S + 4 * π * e * Y - π * e / ((M : ℝ) ^ 2 * Y) with h_def_4
  set log_shift_value := Real.log S + 2 * π * e * Y with h_field_membership
  set φ : ℝ → ℝ := fun θ => Real.log ‖G (circleMap 0 r θ)‖ with hφ
  have hper : Function.Periodic φ (2 * π) := fun θ => by simp only [φ, periodic_circleMap 0 r θ]
  have h_sphere_subset : Metric.sphere (0 : ℂ) |r| ⊆ Metric.closedBall 0 r := by
    rw [abs_of_pos finrank_pos_4]; exact Metric.sphere_subset_closedBall
  have h_val_relation : IntervalIntegrable φ MeasureTheory.volume 0 (2 * π) :=
    MeromorphicOn.circleIntegrable_log_norm (hG.mono h_sphere_subset).meromorphicOn
  have hint : ∀ a b, IntervalIntegrable φ MeasureTheory.volume a b :=
    hper.intervalIntegrable₀ two_pi_pos.ne' h_val_relation
  have hae : ∀ᵐ θ, G (circleMap 0 r θ) ≠ 0 := by
    have h1 : G ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin (Metric.closedBall (0 : ℂ) r) :=
      hG.preimage_zero_mem_codiscreteWithin g_zero_ne_zero (by simp [finrank_pos_4.le]) (Metric.isConnected_closedBall finrank_pos_4.le)
    have h3 := circleMap_preimage_codiscrete finrank_pos_4.ne' (Filter.codiscreteWithin_mono h_sphere_subset h1)
    have h4 := ae_restrict_le_codiscreteWithin (μ := MeasureTheory.volume)
      MeasurableSet.univ h3
    rw [MeasureTheory.Measure.restrict_univ] at h4
    exact h4

  set a := 2 * π * (-1 / (M : ℝ) - Y) with ha
  have h_valid_pair : 4 * π * Y ≤ 2 * π := by
    have h4 : 4 * (M : ℝ) ^ 2 * Y ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at m_sum_le_y; linarith
    have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
    have h_card_sum_bound : 4 * Y ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ 4 * Y)]
    nlinarith [pi_pos, mul_le_mul_of_nonneg_left h_card_sum_bound pi_pos.le]
  have h_majorant_bound : circleAverage (fun z => Real.log ‖G z‖) 0 r =
      (2 * π)⁻¹ * ((∫ θ in a..a + 4 * π * Y, φ θ) + ∫ θ in a + 4 * π * Y..a + 2 * π, φ θ) := by
    rw [circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    congr 1
    have := hper.intervalIntegral_add_eq 0 a
    rw [zero_add] at this
    exact this
  have h_integral_bound : (∫ θ in a..a + 4 * π * Y, φ θ) ≤ 4 * π * Y * log_expr := by
    have h := intervalIntegral.integral_mono_ae_restrict (by have := pi_pos; nlinarith : a ≤ a + 4 * π * Y)
      (hint _ _) (intervalIntegrable_const (c := log_expr)) ?_
    · simpa [intervalIntegral.integral_const] using h
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
      MeasureTheory.ae_restrict_of_ae hae] with θ hθ kernel_nonzero
    have zero_character_bounded_denominator := analytic_coefficient_inequality.circle_map_qparam_identity Y θ
    set x := θ / (2 * π) with hx
    have h_tau_im_pos : 0 < ((x : ℂ) + Y * Complex.I).im := by simp [hY]
    set τ : ℍ := ⟨_, h_tau_im_pos⟩
    have hq : circleMap 0 r θ = Function.Periodic.qParam 1 (τ : ℂ) := zero_character_bounded_denominator
    have hasFDeriv_re_of_hasDerivAt : τ.re = x := by simp [τ, UpperHalfPlane.re]
    have hasFDeriv_im_of_hasDerivAt : τ.im = Y := by simp [τ, UpperHalfPlane.im]
    have hx1 : -1 / (M : ℝ) - Y ≤ x := by
      rw [hx, le_div_iff₀ two_pi_pos]; linarith [hθ.1]
    have hx2 : x ≤ -1 / (M : ℝ) + Y := by
      rw [hx, div_le_iff₀ two_pi_pos]; linarith [hθ.2]
    have inv_mul_cancel_2 : (M : ℝ) * (-1 / (M : ℝ)) = -1 := by field_simp
    have h_intro_b : |(M : ℝ) * τ.re + 1| ≤ M * Y := by
      rw [hasFDeriv_re_of_hasDerivAt, abs_le]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hx1 m_pos_x.le]
      · nlinarith [mul_le_mul_of_nonneg_left hx2 m_pos_x.le]
    have := analytic_coefficient_inequality.log_coefficient_bound_modular hM hY m_sum_le_y hK h_u_pos hmax hasFDeriv_im_of_hasDerivAt h_intro_b (hdom τ hasFDeriv_im_of_hasDerivAt h_intro_b) (hq ▸ kernel_nonzero)
    simp only [φ]
    rw [hq]
    exact this
  have integral_bound : (∫ θ in a + 4 * π * Y..a + 2 * π, φ θ) ≤ (2 * π - 4 * π * Y) * log_shift_value := by
    have h := intervalIntegral.integral_mono_ae_restrict (by linarith : a + 4 * π * Y ≤ a + 2 * π)
      (hint _ _) (intervalIntegrable_const (c := log_shift_value)) ?_
    · simpa [intervalIntegral.integral_const, show a + 2 * π - (a + 4 * π * Y) = 2 * π - 4 * π * Y by
        ring] using h
    filter_upwards [MeasureTheory.ae_restrict_of_ae hae] with θ kernel_nonzero
    have hn : ‖circleMap 0 r θ‖ ≤ r := by simp [abs_of_pos finrank_pos_4]
    have h1 := Real.log_le_log (norm_pos_iff.2 kernel_nonzero) (hmax _ hn)
    rw [Real.log_div h_u_pos.ne' (pow_pos finrank_pos_4 e).ne', Real.log_pow, hr, Real.log_exp] at h1
    simp only [φ, log_shift_value]
    linarith
  have left_kernel_of_one_minus_eps := (Real.log_nonneg h_min_spec).trans (analytic_coefficient_inequality.log_jensen_inequality finrank_pos_4 hG g_zero_ne_zero)
  rw [h_majorant_bound] at left_kernel_of_one_minus_eps
  have hsum : 0 ≤ 2 * Y * log_expr + (1 - 2 * Y) * log_shift_value := by
    have h2 : (2 * π)⁻¹ * (4 * π * Y * log_expr + (2 * π - 4 * π * Y) * log_shift_value) =
        2 * Y * log_expr + (1 - 2 * Y) * log_shift_value := by
      field_simp
      ring
    rw [← h2]
    refine left_kernel_of_one_minus_eps.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have h1 : Y * (π * e / ((M : ℝ) ^ 2 * Y)) = π * e / (M : ℝ) ^ 2 := by field_simp
  simp only [log_expr, log_shift_value] at hsum
  linear_combination hsum - 2 * h1


end valuation_height_bounds_4
