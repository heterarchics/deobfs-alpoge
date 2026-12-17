import Mathlib
import Proofs.smoothness_domain_estimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

namespace s_unit_equation_bound

theorem sequence_selector_def (h0 : eisenstein_lambert_series) {z : ℂ} (h1 : 7 / 10 ≤ z.im) (h2 : z.im ≤ 21) :
    1 / 10 ^ 11 ≤ ‖eta_to_fourth z‖ ∧ ‖eta_to_fourth z‖ ≤ 2 ∧ ‖eisenstein_e2 z‖ ≤ 7 ∧ ‖e4_over_eta4_sq z‖ ≤ 10 ^ 24 ∧ ‖eta2_over_eta3_cubed z‖ ≤ 10 ^ 36 ∧
      ‖threshold_count z‖ ≤ 10 ^ 12 := by
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h0.2 z h1
  have main_composite_result_height_bounds := Real.pi_gt_three
  have primrec2_pair_fst := Real.pi_lt_d4
  have q : ‖abc_analytic_foundation.e_anticommutation z‖ ≤ 1 / 20 := by
    rw [q_param_norm_formula, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have bounded_rational_projection_from_linear_map : Real.exp 4 ≤ Real.exp (2 * Real.pi * z.im) := Real.exp_le_exp.2 (by nlinarith)
    have e1 : (5 / 2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    rw [Real.exp_one_pow] at e1
    norm_num at e1
    linarith
  have t1 : ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ≤ 1 := by
    rw [q_param_norm_formula, Real.exp_le_one_iff]
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    nlinarith
  have t2 : 1 / 3 ^ 22 ≤ ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ := by
    rw [q_param_norm_formula, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    have bounded_rational_projection_from_linear_map : Real.exp (2 * Real.pi * (z.im / 6)) ≤ Real.exp ((22 : ℕ) : ℝ) :=
      Real.exp_le_exp.2 (by push_cast; nlinarith)
    rw [← Real.exp_one_pow] at bounded_rational_projection_from_linear_map
    exact bounded_rational_projection_from_linear_map.trans (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 22)
  have t0 : abc_analytic_foundation.e_anticommutation (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have e_operator_linear_combination : ‖eta_to_fourth z‖ = ‖eta_to_fourth z / abc_analytic_foundation.e_anticommutation (z / 6)‖ * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have box_power := norm_le_one_add_of_norm_sub_one_le a_le_t_minus_invR_times_J_with_Q
  have box_scalar_multiple := one_minus_le_norm_of_norm_sub_one_le a_le_t_minus_invR_times_J_with_Q
  have s1 : 1 / 10 ^ 11 ≤ ‖eta_to_fourth z‖ := by
    rw [e_operator_linear_combination]
    calc (1 : ℝ) / 10 ^ 11 ≤ 1 / 2 * (1 / 3 ^ 22) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) t2 (by norm_num) (norm_nonneg _)
  have s2 : ‖eta_to_fourth z‖ ≤ 2 := by
    rw [e_operator_linear_combination]
    calc _ ≤ (2 : ℝ) * 1 := mul_le_mul (by linarith) t1 (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have main_theorem_chain_2_main_implication_chains : ‖(eta_to_fourth z)⁻¹‖ ≤ 10 ^ 11 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [inv_eq_one_div]; exact s1)
  have P : ‖eisenstein_e2 z‖ ≤ 7 := by linarith [norm_le_one_add_of_norm_sub_one_le a1]
  have Q : ‖modular_e4 z‖ ≤ 100 := by linarith [norm_le_one_add_of_norm_sub_one_le a2]
  have R : ‖modular_e6 z‖ ≤ 1000 := by linarith [norm_le_one_add_of_norm_sub_one_le a3]
  refine ⟨s1, s2, P, ?_, ?_, ?_⟩
  · rw [show e4_over_eta4_sq z = modular_e4 z * (eta_to_fourth z)⁻¹ * (eta_to_fourth z)⁻¹ by rw [e4_over_eta4_sq]; ring]
    exact (norm_mul_le_of_norm_le (norm_mul_le_of_norm_le Q main_theorem_chain_2_main_implication_chains) main_theorem_chain_2_main_implication_chains).trans (by norm_num)
  · rw [show eta2_over_eta3_cubed z = modular_e6 z * (eta_to_fourth z)⁻¹ * (eta_to_fourth z)⁻¹ * (eta_to_fourth z)⁻¹ by rw [eta2_over_eta3_cubed]; ring]
    exact (norm_mul_le_of_norm_le (norm_mul_le_of_norm_le (norm_mul_le_of_norm_le R main_theorem_chain_2_main_implication_chains) main_theorem_chain_2_main_implication_chains) main_theorem_chain_2_main_implication_chains).trans (by norm_num)
  · rw [show threshold_count z = eisenstein_e2 z * (eta_to_fourth z)⁻¹ by rw [threshold_count]; ring]
    exact (norm_mul_le_of_norm_le P main_theorem_chain_2_main_implication_chains).trans (by norm_num)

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

theorem fin2_decompose {x x' : ℂ → ℂ} {z₀ : ℂ} (hx : ∀ z ∈ ball z₀ (1 / 20), HasDerivAt x (x' z) z)
    (hd : DifferentiableOn ℂ x' (ball z₀ (1 / 20))) (hM : ∀ z ∈ ball z₀ (1 / 20), ‖x' z‖ ≤ 10 ^ 49)
    (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖) {z : ℂ} (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    1 / 10 ^ 12 ≤ ‖x' z‖ ∧ ‖x z - x z₀‖ ≤ 10 ^ 49 * ‖z - z₀‖ ∧
      ∀ w ∈ closedBall z₀ (1 / 10 ^ 62), ‖z - w‖ ≤ 10 ^ 12 * ‖x z - x w‖ := by
  have pointwise_subset_of_family_eq : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · have := differentiable_function_lipschitz_bound hd hM hz
    have := norm_sub_norm_le (x' z₀) (x' z)
    rw [norm_sub_rev] at this
    linarith
  · exact (convex_ball z₀ (1 / 20)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hx w hw).hasDerivWithinAt) hM (mem_ball_self (by norm_num)) (pointwise_subset_of_family_eq hz)
  · have k := (convex_closedBall z₀ (1 / 10 ^ 62)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => x v - x' z₀ * v) (f' := fun v => x' v - x' z₀)
      (fun v ratio_le_sum_cross => ((hx v (pointwise_subset_of_family_eq ratio_le_sum_cross)).fun_sub (hasDerivAt_const_mul (x' z₀))).hasDerivWithinAt)
      (fun v ratio_le_sum_cross => differentiable_function_lipschitz_bound hd hM ratio_le_sum_cross) hw hz
    have pair_two_eq_add := norm_sub_le (x z - x w) (x z - x' z₀ * z - (x w - x' z₀ * w))
    rw [show x z - x w - (x z - x' z₀ * z - (x w - x' z₀ * w)) = x' z₀ * (z - w) by ring, norm_mul] at pair_two_eq_add
    have := mul_le_mul_of_nonneg_right hm (norm_nonneg (z - w))
    linarith [norm_nonneg (z - w)]

theorem span_power (h0 : eisenstein_lambert_series) (hd : main_inductive_statement_lift_frame_transfer) {z₀ : ℂ} (h1 : 3 / 4 ≤ z₀.im) (h2 : z₀.im ≤ 20) {x x' : ℂ → ℂ}
    (hx : ∀ z ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation, HasDerivAt x (x' z) z ∧ DifferentiableAt ℂ x' z)
    (hM : ∀ z : ℂ, 7 / 10 ≤ z.im → z.im ≤ 21 → ‖x' z‖ ≤ 10 ^ 49) (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖)
    (hp : ∀ U, weakly_constructible (mk_domain_with_re_im U) 1 x)
    (coeff_in_B_if_eval_in_B : ∀ U, InjOn x U → (∀ z ∈ U, x' z ≠ 0) →
      (InjOn e4_over_eta4_sq U ∧ ∀ z ∈ U, eta2_over_eta3_cubed z ≠ 0) ∨ (InjOn eta2_over_eta3_cubed U ∧ ∀ z ∈ U, e4_over_eta4_sq z ≠ 0)) :
    ∃ D, domain_conditions D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U := by
  have pointwise_subset_of_family_eq : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  have im : ∀ z ∈ ball z₀ (1 / 20), 7 / 10 ≤ z.im ∧ z.im ≤ 21 := by
    intro z hz
    have := abs_le.1 ((Complex.abs_im_le_norm (z - z₀)).trans (mem_ball_iff_norm.1 hz).le)
    rw [Complex.sub_im] at this
    constructor <;> linarith
  have hc : ∀ z ∈ ball z₀ (1 / 20), z ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation := fun z hz => by
    show 0 < z.im
    linarith [(im z hz).1]
  have ch := fun z hz => fin2_decompose (z := z) (fun z hz => (hx z (hc z hz)).1)
    (fun z hz => (hx z (hc z hz)).2.differentiableWithinAt) (fun z hz => hM z (im z hz).1 (im z hz).2) hm hz
  let u : ℂ → ℂ := fun z => (x z - x z₀) * 10 ^ 74
  let h : ℂ → ℝ := fun z => 1 - ((u z).re * (u z).re + (u z).im * (u z).im)
  have nu : ∀ z, ‖u z‖ = ‖x z - x z₀‖ * 10 ^ 74 := fun z => by simp [u]
  have hh : ∀ z, 0 < h z ↔ ‖u z‖ < 1 := fun z => by
    simp only [h]
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]
  have du : ∀ z ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation, HasDerivAt u (x' z * 10 ^ 74) z :=
    fun z hz => ((hx z hz).1.sub_const _).mul_const _
  have curry_pair : ContinuousOn u (closedBall z₀ (1 / 10 ^ 62)) :=
    fun z hz => (du z (hc z (pointwise_subset_of_family_eq hz))).continuousAt.continuousWithinAt
  have chh : ContinuousOn h (closedBall z₀ (1 / 10 ^ 62)) := by
    have a := Complex.continuous_re.comp_continuousOn curry_pair
    have b := Complex.continuous_im.comp_continuousOn curry_pair
    exact continuousOn_const.sub ((a.mul a).add (b.mul b))
  let U : Set ℂ := {z | z ∈ ball z₀ (1 / 10 ^ 62) ∧ 0 < h z}
  have hU : IsOpen U := normalized_domain_open isOpen_ball (chh.mono ball_subset_closedBall)
  have h_subset_closed : ∀ z ∈ U, z ∈ closedBall z₀ (1 / 10 ^ 62) := fun z hz => ball_subset_closedBall hz.1
  have pre : exterior_clifford_module_structure (mk_domain_with_re_im U) 5 := by
    refine domain_satisfies_smoothness_condition_at_level_5 h0 hd hU (fun z hz => hc z (pointwise_subset_of_family_eq (h_subset_closed z hz))) (coeff_in_B_if_eval_in_B U ?_ fun z hz => ?_)
    · intro z hz w hw e
      have := (ch z (h_subset_closed z hz)).2.2 w (h_subset_closed w hw)
      rw [e, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    · exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (ch z (h_subset_closed z hz)).1)
  have pu : weakly_constructible (mk_domain_with_re_im U) 1 u := complex_majorant_mul (complex_majorant_sub (hp U) (complex_majorant_const 1 _)) (complex_majorant_const 0 _)
  obtain ⟨pr, pi⟩ := complex_majorant_iff_re_im.1 pu
  have c := compact_set_of_matrices (O := ball z₀ (1 / 10 ^ 62)) (nn := fun _ => 0) isClosed_closedBall ball_subset_closedBall chh
    continuousOn_const (fun z hz k => by
      have a := (ch z hz).2.2 z₀ (mem_closedBall_self (by norm_num))
      rw [hh, nu] at k
      rw [mem_ball_iff_norm]
      linarith) (fun R => isBounded_closedBall.subset fun z hz => hz.1)
  obtain ⟨D, hD, scaled_product_param⟩ := disjunction_bound_unification h0 hd pre (by norm_num) (h := h) (nn := fun _ => 0)
    (sub_2 (const_nat_is_pred 2 1) ((pr.mul pr).add (pi.mul pi))) (const_nat_is_pred 2 0) (fun z hz => hz.2) (fun _ => le_rfl) c (by
    refine ⟨fun _ => threshold_count z₀, fun _ => 1, fun _ => 1, z₀, ![fun z => (u z).re, fun z => (u z).im, fun _ => 0],
      complex_majorant_const 2 _, complex_majorant_const 2 _, complex_majorant_const 2 _, differentiableOn_const _, differentiableOn_const _, ?_, fun z hz => ?_⟩
    · intro i
      fin_cases i
      exacts [pr.mono (by norm_num), pi.mono (by norm_num), const_nat_is_pred 2 0]
    have integral_root_selector := pointwise_subset_of_family_eq (h_subset_closed z hz)
    obtain ⟨-, s2, P, G2, -, is_real_vector⟩ := sequence_selector_def h0 (im z integral_root_selector).1 (im z integral_root_selector).2
    obtain ⟨-, -, -, -, snd_equivariant_maps_and_constructible_functions_2, -, -, height_data_distance, -⟩ := h0.1 z (hc z integral_root_selector)
    have r1 : ‖threshold_count z - threshold_count z₀‖ ≤ 1 / 2 := (differentiable_function_lipschitz_bound
      (fun w hw => (h0.1 w (hc w hw)).2.2.2.2.2.2.2.1.differentiableAt.differentiableWithinAt)
      (fun w hw => (sequence_selector_def h0 (im w hw).1 (im w hw).2).2.2.2.2.2) (h_subset_closed z hz)).trans (by norm_num)
    have u1 := ((hh z).1 hz.2).le
    have term_one_x : ‖z - z₀‖ ≤ 1 / 20 := (mem_ball_iff_norm.1 integral_root_selector).le
    have o : ‖(1 : ℂ)‖ ≤ 1 := by simp
    refine ⟨by simp, by rw [mul_one]; linarith, ?_, (norm_mul_le_of_norm_le (norm_mul_le_of_norm_le term_one_x s2) o).trans (by norm_num), fun e => ?_⟩
    · intro i
      fin_cases i
      exacts [(Complex.abs_re_le_norm _).trans u1, (Complex.abs_im_le_norm _).trans u1, by simp]
    have var_index_eq := ((hasDerivAt_id' z).sub_const z₀).fun_mul snd_equivariant_maps_and_constructible_functions_2
    have nat_index_eq := (var_index_eq.mul_const 1).deriv
    have pair_two_eq_add := (var_index_eq.fun_mul (height_data_distance.sub_const (threshold_count z₀))).deriv
    have product_bound_cubic_analytic_iteration_bounds : ‖eta_to_fourth z * threshold_count z / 6‖ ≤ 2 * 10 ^ 12 := by
      have := norm_mul_le_of_norm_le s2 is_real_vector
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have h_pow_ne_zero_7 : ‖-(threshold_count z ^ 2 + e4_over_eta4_sq z) / 12‖ ≤ 10 ^ 24 := by
      have := norm_add_le_of_norm_le (norm_mul_le_of_norm_le is_real_vector is_real_vector) G2
      rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
    have index_three := norm_add_le_of_norm_le (norm_mul_le_of_norm_le o s2) (norm_mul_le_of_norm_le term_one_x (norm_mul_le_of_norm_le (norm_mul_le_of_norm_le norm_of_pi_upper_bound s2) product_bound_cubic_analytic_iteration_bounds))
    have box_power := norm_mul_le_of_norm_le index_three o
    have box_scalar_multiple := norm_add_le_of_norm_le (norm_mul_le_of_norm_le index_three r1) (norm_mul_le_of_norm_le (norm_mul_le_of_norm_le term_one_x s2) (norm_mul_le_of_norm_le (norm_mul_le_of_norm_le norm_of_pi_upper_bound s2) h_pow_ne_zero_7))
    rw [← nat_index_eq] at box_power
    rw [← pair_two_eq_add] at box_scalar_multiple
    have card_le_two_pow_threshold : |(two_pi_i * eisenstein_e2 z / 6 * e).im| ≤ 9 * ‖e‖ := by
      refine (Complex.abs_im_le_norm _).trans (norm_mul_le_of_norm_le ?_ le_rfl)
      have := norm_mul_le_of_norm_le norm_of_pi_upper_bound P
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have complex_expression_le_bound : 10 ^ 62 * ‖e‖ ≤ ‖x' z * 10 ^ 74 * e‖ := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := (ch z (h_subset_closed z hz)).1
      simp only [norm_pow, Complex.norm_ofNat]
      linarith
    have bound_le_two_pow_threshold := Complex.norm_le_abs_re_add_abs_im (x' z * 10 ^ 74 * e)
    rw [← fderiv_re_eq_mul_re (du z (hc z integral_root_selector)), ← fderiv_im_eq_mul_im (du z (hc z integral_root_selector))] at bound_le_two_pow_threshold
    have poly_struct_invariance := mul_le_mul_of_nonneg_right (add_le_add box_power box_scalar_multiple) (norm_nonneg e)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [abs_nonneg (fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z e), norm_nonneg e])
  refine ⟨D, hD, fun z hz => ?_⟩
  rw [scaled_product_param]
  have integral_root_selector : z ∈ ball z₀ (1 / 10 ^ 62) := ball_subset_ball (by norm_num) hz
  refine ⟨integral_root_selector, ?_⟩
  have := (ch z (ball_subset_closedBall integral_root_selector)).2.1
  have := mem_ball_iff_norm.1 hz
  rw [hh, nu]
  linarith

end s_unit_equation_bound

open s_unit_equation_bound in
theorem main_implication_chain_lift_frame_transfer_3 : eisenstein_lambert_series → threshold_at_least_one_diophantine_approximation → main_inductive_statement_lift_frame_transfer → s_unit_equation_bound := by
  intro h0 _ hd z₀ h1 h2
  obtain ⟨s1, -⟩ := sequence_selector_def h0 (z := z₀) (by linarith) (by linarith)
  have s_component_2 : 6 * (1 / 10 ^ 11) ≤ ‖two_pi_i‖ * ‖eta_to_fourth z₀‖ := mul_le_mul norm_of_pi_lower_bound s1 (by norm_num) (norm_nonneg _)
  by_cases k : 1 ≤ ‖eta2_over_eta3_cubed z₀‖
  · refine span_power h0 hd h1 h2 (x := e4_over_eta4_sq) (x' := fun z => two_pi_i * eta_to_fourth z * (-eta2_over_eta3_cubed z / 3)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ primrec2_double_plus_one fun U hi hn => Or.inl ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, snd_equivariant_maps_and_constructible_functions_2, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d2, (snd_equivariant_maps_and_constructible_functions_2.differentiableAt.const_mul _).fun_mul (d3.differentiableAt.fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, -, field_torsion_bound, -⟩ := sequence_selector_def h0 a b
      have : ‖-eta2_over_eta3_cubed z / 3‖ ≤ 10 ^ 36 := by
        rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith
      exact (norm_mul_le_of_norm_le (norm_mul_le_of_norm_le norm_of_pi_upper_bound s2) this).trans (by norm_num)
    · simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
      nlinarith
  · have pair_two_eq_add : 1 ≤ ‖e4_over_eta4_sq z₀‖ := by
      by_contra pair_two_eq_add
      push Not at k pair_two_eq_add
      have torus_element_in_commutator := (h0.1 z₀ (by show 0 < z₀.im; linarith)).2.2.1
      have a := norm_sub_le (e4_over_eta4_sq z₀ ^ 3) (eta2_over_eta3_cubed z₀ ^ 2)
      rw [torus_element_in_commutator, norm_pow, norm_pow] at a
      simp only [Complex.norm_ofNat] at a
      linarith [pow_le_one₀ (n := 3) (norm_nonneg _) pair_two_eq_add.le, pow_le_one₀ (n := 2) (norm_nonneg _) k.le]
    refine span_power h0 hd h1 h2 (x := eta2_over_eta3_cubed) (x' := fun z => two_pi_i * eta_to_fourth z * (-e4_over_eta4_sq z ^ 2 / 2)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ main_composite_result_height_bounds fun U hi hn => Or.inr ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, snd_equivariant_maps_and_constructible_functions_2, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d3, (snd_equivariant_maps_and_constructible_functions_2.differentiableAt.const_mul _).fun_mul
        ((d2.differentiableAt.fun_pow 2).fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, G2, -⟩ := sequence_selector_def h0 a b
      have : ‖-e4_over_eta4_sq z ^ 2 / 2‖ ≤ 10 ^ 48 / 2 := by
        have := norm_mul_le_of_norm_le G2 G2
        rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
      exact (norm_mul_le_of_norm_le (norm_mul_le_of_norm_le norm_of_pi_upper_bound s2) this).trans (by norm_num)
    · have := one_le_pow₀ (n := 2) pair_two_eq_add
      simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat]
      nlinarith

end

end bounded_height_finiteness.K
