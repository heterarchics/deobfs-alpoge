import Mathlib
import Proofs.smoothness_domain_estimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

namespace s_unit_equation_bound

theorem sequence_selector_def (h0 : eisenstein_lambert_series) {z : ℂ} (h1 : 7 / 10 ≤ z.im) (h2 : z.im ≤ 21) :
    1 / 10 ^ 11 ≤ ‖eta_to_fourth z‖ ∧ ‖eta_to_fourth z‖ ≤ 2 ∧ ‖eisenstein_e2 z‖ ≤ 7 ∧ ‖pair_with_shift z‖ ≤ 10 ^ 24 ∧ ‖eta2_over_eta3_cubed z‖ ≤ 10 ^ 36 ∧
      ‖threshold_count z‖ ≤ 10 ^ 12 := by
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h0.2 z h1
  have two_pow_le_ack_three := Real.pi_gt_three
  have pow_four_le_two_pow := Real.pi_lt_d4
  have q : ‖abc_analytic_foundation.exp_decay_factor z‖ ≤ 1 / 20 := by
    rw [q_param_norm_formula, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have eventually_property_c_at_top : Real.exp 4 ≤ Real.exp (2 * Real.pi * z.im) := Real.exp_le_exp.2 (by nlinarith)
    have e1 : (5 / 2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    rw [Real.exp_one_pow] at e1
    norm_num at e1
    linarith
  have t1 : ‖abc_analytic_foundation.exp_decay_factor (z / 6)‖ ≤ 1 := by
    rw [q_param_norm_formula, Real.exp_le_one_iff]
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    nlinarith
  have t2 : 1 / 3 ^ 22 ≤ ‖abc_analytic_foundation.exp_decay_factor (z / 6)‖ := by
    rw [q_param_norm_formula, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    have eventually_property_c_at_top : Real.exp (2 * Real.pi * (z.im / 6)) ≤ Real.exp ((22 : ℕ) : ℝ) :=
      Real.exp_le_exp.2 (by push_cast; nlinarith)
    rw [← Real.exp_one_pow] at eventually_property_c_at_top
    exact eventually_property_c_at_top.trans (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 22)
  have t0 : abc_analytic_foundation.exp_decay_factor (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have twisted_eval_hom : ‖eta_to_fourth z‖ = ‖eta_to_fourth z / abc_analytic_foundation.exp_decay_factor (z / 6)‖ * ‖abc_analytic_foundation.exp_decay_factor (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have bound_iterated := norm_le_one_add_of_norm_sub_one_le a_le_t_minus_invR_times_J_with_Q
  have k_leq_R_bound := one_minus_le_norm_of_norm_sub_one_le a_le_t_minus_invR_times_J_with_Q
  have s1 : 1 / 10 ^ 11 ≤ ‖eta_to_fourth z‖ := by
    rw [twisted_eval_hom]
    calc (1 : ℝ) / 10 ^ 11 ≤ 1 / 2 * (1 / 3 ^ 22) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) t2 (by norm_num) (norm_nonneg _)
  have s2 : ‖eta_to_fourth z‖ ≤ 2 := by
    rw [twisted_eval_hom]
    calc _ ≤ (2 : ℝ) * 1 := mul_le_mul (by linarith) t1 (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have cancellation_mod_three : ‖(eta_to_fourth z)⁻¹‖ ≤ 10 ^ 11 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [inv_eq_one_div]; exact s1)
  have P : ‖eisenstein_e2 z‖ ≤ 7 := by linarith [norm_le_one_add_of_norm_sub_one_le a1]
  have Q : ‖modular_e4 z‖ ≤ 100 := by linarith [norm_le_one_add_of_norm_sub_one_le a2]
  have R : ‖modular_e6 z‖ ≤ 1000 := by linarith [norm_le_one_add_of_norm_sub_one_le a3]
  refine ⟨s1, s2, P, ?_, ?_, ?_⟩
  · rw [show pair_with_shift z = modular_e4 z * (eta_to_fourth z)⁻¹ * (eta_to_fourth z)⁻¹ by rw [pair_with_shift]; ring]
    exact (matrix_norm_mul_le (matrix_norm_mul_le Q cancellation_mod_three) cancellation_mod_three).trans (by norm_num)
  · rw [show eta2_over_eta3_cubed z = modular_e6 z * (eta_to_fourth z)⁻¹ * (eta_to_fourth z)⁻¹ * (eta_to_fourth z)⁻¹ by rw [eta2_over_eta3_cubed]; ring]
    exact (matrix_norm_mul_le (matrix_norm_mul_le (matrix_norm_mul_le R cancellation_mod_three) cancellation_mod_three) cancellation_mod_three).trans (by norm_num)
  · rw [show threshold_count z = eisenstein_e2 z * (eta_to_fourth z)⁻¹ by rw [threshold_count]; ring]
    exact (matrix_norm_mul_le P cancellation_mod_three).trans (by norm_num)

theorem differentiable_function_lipschitz_bound {f : ℂ → ℂ} {z₀ z : ℂ} {M : ℝ} (hd : DifferentiableOn ℂ f (ball z₀ (1 / 20)))
    (hM : ∀ w ∈ ball z₀ (1 / 20), ‖f w‖ ≤ M) (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    ‖f z - f z₀‖ ≤ 40 * M / 10 ^ 62 := by
  have m0 := hM z₀ (mem_ball_self (by norm_num))
  have k := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M) hd (fun w hw => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f w) (f z₀), hM w hw]) (closedBall_subset_ball (by norm_num) hz)
  rw [dist_eq_norm] at k
  have := mul_le_mul_of_nonneg_left (mem_closedBall.1 hz)
    (show 0 ≤ 2 * M / (1 / 20) by linarith [norm_nonneg (f z₀)])
  linarith

theorem p_adic_lift_bound {x x' : ℂ → ℂ} {z₀ : ℂ} (hx : ∀ z ∈ ball z₀ (1 / 20), HasDerivAt x (x' z) z)
    (hd : DifferentiableOn ℂ x' (ball z₀ (1 / 20))) (hM : ∀ z ∈ ball z₀ (1 / 20), ‖x' z‖ ≤ 10 ^ 49)
    (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖) {z : ℂ} (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    1 / 10 ^ 12 ≤ ‖x' z‖ ∧ ‖x z - x z₀‖ ≤ 10 ^ 49 * ‖z - z₀‖ ∧
      ∀ w ∈ closedBall z₀ (1 / 10 ^ 62), ‖z - w‖ ≤ 10 ^ 12 * ‖x z - x w‖ := by
  have block_extract_lower_right : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · have := differentiable_function_lipschitz_bound hd hM hz
    have := norm_sub_norm_le (x' z₀) (x' z)
    rw [norm_sub_rev] at this
    linarith
  · exact (convex_ball z₀ (1 / 20)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hx w hw).hasDerivWithinAt) hM (mem_ball_self (by norm_num)) (block_extract_lower_right hz)
  · have k := (convex_closedBall z₀ (1 / 10 ^ 62)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => x v - x' z₀ * v) (f' := fun v => x' v - x' z₀)
      (fun v boolean_component_weight => ((hx v (block_extract_lower_right boolean_component_weight)).fun_sub (hasDerivAt_const_mul (x' z₀))).hasDerivWithinAt)
      (fun v boolean_component_weight => differentiable_function_lipschitz_bound hd hM boolean_component_weight) hw hz
    have matrix_left_inverse := norm_sub_le (x z - x w) (x z - x' z₀ * z - (x w - x' z₀ * w))
    rw [show x z - x w - (x z - x' z₀ * z - (x w - x' z₀ * w)) = x' z₀ * (z - w) by ring, norm_mul] at matrix_left_inverse
    have := mul_le_mul_of_nonneg_right hm (norm_nonneg (z - w))
    linarith [norm_nonneg (z - w)]

theorem span_power (h0 : eisenstein_lambert_series) (hd : main_inductive_statement_lift_frame_transfer) {z₀ : ℂ} (h1 : 3 / 4 ≤ z₀.im) (h2 : z₀.im ≤ 20) {x x' : ℂ → ℂ}
    (hx : ∀ z ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, HasDerivAt x (x' z) z ∧ DifferentiableAt ℂ x' z)
    (hM : ∀ z : ℂ, 7 / 10 ≤ z.im → z.im ≤ 21 → ‖x' z‖ ≤ 10 ^ 49) (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖)
    (hp : ∀ U, weakly_constructible (mk_domain_with_re_im U) 1 x)
    (neg_low_s : ∀ U, InjOn x U → (∀ z ∈ U, x' z ≠ 0) →
      (InjOn pair_with_shift U ∧ ∀ z ∈ U, eta2_over_eta3_cubed z ≠ 0) ∨ (InjOn eta2_over_eta3_cubed U ∧ ∀ z ∈ U, pair_with_shift z ≠ 0)) :
    ∃ D, domain_conditions D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U := by
  have block_extract_lower_right : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  have im : ∀ z ∈ ball z₀ (1 / 20), 7 / 10 ≤ z.im ∧ z.im ≤ 21 := by
    intro z hz
    have := abs_le.1 ((Complex.abs_im_le_norm (z - z₀)).trans (mem_ball_iff_norm.1 hz).le)
    rw [Complex.sub_im] at this
    constructor <;> linarith
  have hc : ∀ z ∈ ball z₀ (1 / 20), z ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := fun z hz => by
    show 0 < z.im
    linarith [(im z hz).1]
  have ch := fun z hz => p_adic_lift_bound (z := z) (fun z hz => (hx z (hc z hz)).1)
    (fun z hz => (hx z (hc z hz)).2.differentiableWithinAt) (fun z hz => hM z (im z hz).1 (im z hz).2) hm hz
  let u : ℂ → ℂ := fun z => (x z - x z₀) * 10 ^ 74
  let h : ℂ → ℝ := fun z => 1 - ((u z).re * (u z).re + (u z).im * (u z).im)
  have nu : ∀ z, ‖u z‖ = ‖x z - x z₀‖ * 10 ^ 74 := fun z => by simp [u]
  have hh : ∀ z, 0 < h z ↔ ‖u z‖ < 1 := fun z => by
    simp only [h]
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]
  have du : ∀ z ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, HasDerivAt u (x' z * 10 ^ 74) z :=
    fun z hz => ((hx z hz).1.sub_const _).mul_const _
  have wronskian_growth_bound : ContinuousOn u (closedBall z₀ (1 / 10 ^ 62)) :=
    fun z hz => (du z (hc z (block_extract_lower_right hz))).continuousAt.continuousWithinAt
  have chh : ContinuousOn h (closedBall z₀ (1 / 10 ^ 62)) := by
    have a := Complex.continuous_re.comp_continuousOn wronskian_growth_bound
    have b := Complex.continuous_im.comp_continuousOn wronskian_growth_bound
    exact continuousOn_const.sub ((a.mul a).add (b.mul b))
  let U : Set ℂ := {z | z ∈ ball z₀ (1 / 10 ^ 62) ∧ 0 < h z}
  have hU : IsOpen U := cocycle_ray_open isOpen_ball (chh.mono ball_subset_closedBall)
  have h_subset_closed : ∀ z ∈ U, z ∈ closedBall z₀ (1 / 10 ^ 62) := fun z hz => ball_subset_closedBall hz.1
  have pre : main_hypothesis_bundle_derivation_property_equivalence (mk_domain_with_re_im U) 5 := by
    refine domain_satisfies_smoothness_condition_at_level_5 h0 hd hU (fun z hz => hc z (block_extract_lower_right (h_subset_closed z hz))) (neg_low_s U ?_ fun z hz => ?_)
    · intro z hz w hw e
      have := (ch z (h_subset_closed z hz)).2.2 w (h_subset_closed w hw)
      rw [e, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    · exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (ch z (h_subset_closed z hz)).1)
  have pu : weakly_constructible (mk_domain_with_re_im U) 1 u := complex_majorant_mul (complex_majorant_sub (hp U) (complex_majorant_const 1 _)) (complex_majorant_const 0 _)
  obtain ⟨pr, pi⟩ := complex_majorant_iff_re_im.1 pu
  have c := annihilator_is_zero (O := ball z₀ (1 / 10 ^ 62)) (nn := fun _ => 0) isClosed_closedBall ball_subset_closedBall chh
    continuousOn_const (fun z hz k => by
      have a := (ch z hz).2.2 z₀ (mem_closedBall_self (by norm_num))
      rw [hh, nu] at k
      rw [mem_ball_iff_norm]
      linarith) (fun R => isBounded_closedBall.subset fun z hz => hz.1)
  obtain ⟨D, hD, def_adjoint_commutator⟩ := loc_product_form_transfer h0 hd pre (by norm_num) (h := h) (nn := fun _ => 0)
    (sub_2 (ring_hom_agreement_on_vanishing_elements 2 1) ((pr.mul pr).add (pi.mul pi))) (ring_hom_agreement_on_vanishing_elements 2 0) (fun z hz => hz.2) (fun _ => le_rfl) c (by
    refine ⟨fun _ => threshold_count z₀, fun _ => 1, fun _ => 1, z₀, ![fun z => (u z).re, fun z => (u z).im, fun _ => 0],
      complex_majorant_const 2 _, complex_majorant_const 2 _, complex_majorant_const 2 _, differentiableOn_const _, differentiableOn_const _, ?_, fun z hz => ?_⟩
    · intro i
      fin_cases i
      exacts [pr.mono (by norm_num), pi.mono (by norm_num), ring_hom_agreement_on_vanishing_elements 2 0]
    have map_to_V := block_extract_lower_right (h_subset_closed z hz)
    obtain ⟨-, s2, P, G2, -, is_real_vector⟩ := sequence_selector_def h0 (im z map_to_V).1 (im z map_to_V).2
    obtain ⟨-, -, -, -, combine_tori, -, -, height_data_distance, -⟩ := h0.1 z (hc z map_to_V)
    have r1 : ‖threshold_count z - threshold_count z₀‖ ≤ 1 / 2 := (differentiable_function_lipschitz_bound
      (fun w hw => (h0.1 w (hc w hw)).2.2.2.2.2.2.2.1.differentiableAt.differentiableWithinAt)
      (fun w hw => (sequence_selector_def h0 (im w hw).1 (im w hw).2).2.2.2.2.2) (h_subset_closed z hz)).trans (by norm_num)
    have u1 := ((hh z).1 hz.2).le
    have integer_matrix_one : ‖z - z₀‖ ≤ 1 / 20 := (mem_ball_iff_norm.1 map_to_V).le
    have o : ‖(1 : ℂ)‖ ≤ 1 := by simp
    refine ⟨by simp, by rw [mul_one]; linarith, ?_, (matrix_norm_mul_le (matrix_norm_mul_le integer_matrix_one s2) o).trans (by norm_num), fun e => ?_⟩
    · intro i
      fin_cases i
      exacts [(Complex.abs_re_le_norm _).trans u1, (Complex.abs_im_le_norm _).trans u1, by simp]
    have kappa_injective := ((hasDerivAt_id' z).sub_const z₀).fun_mul combine_tori
    have matrix_right_inverse := (kappa_injective.mul_const 1).deriv
    have matrix_left_inverse := (kappa_injective.fun_mul (height_data_distance.sub_const (threshold_count z₀))).deriv
    have product_bound_cubic_analytic_iteration_bounds : ‖eta_to_fourth z * threshold_count z / 6‖ ≤ 2 * 10 ^ 12 := by
      have := matrix_norm_mul_le s2 is_real_vector
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have h_pow_ne_zero_6 : ‖-(threshold_count z ^ 2 + pair_with_shift z) / 12‖ ≤ 10 ^ 24 := by
      have := norm_add_le_of_norm_le (matrix_norm_mul_le is_real_vector is_real_vector) G2
      rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
    have index_three := norm_add_le_of_norm_le (matrix_norm_mul_le o s2) (matrix_norm_mul_le integer_matrix_one (matrix_norm_mul_le (matrix_norm_mul_le norm_of_pi_upper_bound s2) product_bound_cubic_analytic_iteration_bounds))
    have bound_iterated := matrix_norm_mul_le index_three o
    have k_leq_R_bound := norm_add_le_of_norm_le (matrix_norm_mul_le index_three r1) (matrix_norm_mul_le (matrix_norm_mul_le integer_matrix_one s2) (matrix_norm_mul_le (matrix_norm_mul_le norm_of_pi_upper_bound s2) h_pow_ne_zero_6))
    rw [← matrix_right_inverse] at bound_iterated
    rw [← matrix_left_inverse] at k_leq_R_bound
    have card_le_two_pow_T : |(two_pi_i * eisenstein_e2 z / 6 * e).im| ≤ 9 * ‖e‖ := by
      refine (Complex.abs_im_le_norm _).trans (matrix_norm_mul_le ?_ le_rfl)
      have := matrix_norm_mul_le norm_of_pi_upper_bound P
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have block_matrix_assembly : 10 ^ 62 * ‖e‖ ≤ ‖x' z * 10 ^ 74 * e‖ := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := (ch z (h_subset_closed z hz)).1
      simp only [norm_pow, Complex.norm_ofNat]
      linarith
    have le_two_pow_T := Complex.norm_le_abs_re_add_abs_im (x' z * 10 ^ 74 * e)
    rw [← fderiv_re_eq_mul_re (du z (hc z map_to_V)), ← fderiv_im_eq_mul_im (du z (hc z map_to_V))] at le_two_pow_T
    have poly_struct_invariance := mul_le_mul_of_nonneg_right (add_le_add bound_iterated k_leq_R_bound) (norm_nonneg e)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [abs_nonneg (fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z e), norm_nonneg e])
  refine ⟨D, hD, fun z hz => ?_⟩
  rw [def_adjoint_commutator]
  have map_to_V : z ∈ ball z₀ (1 / 10 ^ 62) := ball_subset_ball (by norm_num) hz
  refine ⟨map_to_V, ?_⟩
  have := (ch z (ball_subset_closedBall map_to_V)).2.1
  have := mem_ball_iff_norm.1 hz
  rw [hh, nu]
  linarith

end s_unit_equation_bound

open s_unit_equation_bound in
theorem main_implication_chain_lift_frame_transfer_3 : eisenstein_lambert_series → adjoin_range_T → main_inductive_statement_lift_frame_transfer → s_unit_equation_bound := by
  intro h0 _ hd z₀ h1 h2
  obtain ⟨s1, -⟩ := sequence_selector_def h0 (z := z₀) (by linarith) (by linarith)
  have existence_of_torsion_free_subalgebra : 6 * (1 / 10 ^ 11) ≤ ‖two_pi_i‖ * ‖eta_to_fourth z₀‖ := mul_le_mul norm_of_pi_lower_bound s1 (by norm_num) (norm_nonneg _)
  by_cases k : 1 ≤ ‖eta2_over_eta3_cubed z₀‖
  · refine span_power h0 hd h1 h2 (x := pair_with_shift) (x' := fun z => two_pi_i * eta_to_fourth z * (-eta2_over_eta3_cubed z / 3)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ p_ne_two_jet_integral_uniqueness fun U hi hn => Or.inl ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, combine_tori, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d2, (combine_tori.differentiableAt.const_mul _).fun_mul (d3.differentiableAt.fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, -, ad_cubed_eq_ad, -⟩ := sequence_selector_def h0 a b
      have : ‖-eta2_over_eta3_cubed z / 3‖ ≤ 10 ^ 36 := by
        rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith
      exact (matrix_norm_mul_le (matrix_norm_mul_le norm_of_pi_upper_bound s2) this).trans (by norm_num)
    · simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
      nlinarith
  · have matrix_left_inverse : 1 ≤ ‖pair_with_shift z₀‖ := by
      by_contra matrix_left_inverse
      push Not at k matrix_left_inverse
      have torus_element_in_commutator := (h0.1 z₀ (by show 0 < z₀.im; linarith)).2.2.1
      have a := norm_sub_le (pair_with_shift z₀ ^ 3) (eta2_over_eta3_cubed z₀ ^ 2)
      rw [torus_element_in_commutator, norm_pow, norm_pow] at a
      simp only [Complex.norm_ofNat] at a
      linarith [pow_le_one₀ (n := 3) (norm_nonneg _) matrix_left_inverse.le, pow_le_one₀ (n := 2) (norm_nonneg _) k.le]
    refine span_power h0 hd h1 h2 (x := eta2_over_eta3_cubed) (x' := fun z => two_pi_i * eta_to_fourth z * (-pair_with_shift z ^ 2 / 2)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ two_pow_le_ack_three fun U hi hn => Or.inr ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, combine_tori, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d3, (combine_tori.differentiableAt.const_mul _).fun_mul
        ((d2.differentiableAt.fun_pow 2).fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, G2, -⟩ := sequence_selector_def h0 a b
      have : ‖-pair_with_shift z ^ 2 / 2‖ ≤ 10 ^ 48 / 2 := by
        have := matrix_norm_mul_le G2 G2
        rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
      exact (matrix_norm_mul_le (matrix_norm_mul_le norm_of_pi_upper_bound s2) this).trans (by norm_num)
    · have := one_le_pow₀ (n := 2) matrix_left_inverse
      simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat]
      nlinarith

end

end bounded_height_finiteness.K
