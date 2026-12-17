import Proofs.analytic_equiv_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)

theorem analytic_equiv_property_implication : main_implication_3_number_theoretic_transfer := by
  intro main_implication_one_holds_number_theoretic_transfer aeval_valuation_one_preserved g β han hm u₀ h₀ u hu
  obtain ⟨C, -, hC⟩ := aeval_valuation_one_preserved g
  have h₀' : 0 < u₀.im := h₀
  have hu' : 0 < u.im := hu
  have hsq : ∀ z w : ℂ, ‖z - (starRingEnd ℂ) w‖ ^ 2 - ‖z - w‖ ^ 2 = 4 * (z.im * w.im) := by
    intro z w
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have kernel_nonzero : ∀ z : ℂ, 0 < z.im → z - (starRingEnd ℂ) u₀ ≠ 0 := by
    intro z hz e
    have := congrArg Complex.im e
    simp at this
    linarith
  let φ : ℂ → ℂ := fun t => (u₀ - (starRingEnd ℂ) u₀ * t) / (1 - t)
  have h1 : ∀ t ∈ ball (0 : ℂ) 1, 1 - t ≠ 0 := by
    intro t ht e
    rw [← sub_eq_zero.1 e] at ht
    simp at ht
  have hφ : ∀ t ∈ ball (0 : ℂ) 1, φ t ∈ upper_half_plane_abc_analytic_foundation := by
    intro t ht
    have hn : 0 < Complex.normSq (1 - t) := Complex.normSq_pos.2 (h1 t ht)
    have ht' : Complex.normSq t < 1 := by
      rw [← Complex.sq_norm]
      exact pow_lt_one₀ (norm_nonneg _) (by simpa using ht) two_ne_zero
    change 0 < Complex.im (_ / _)
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ hn
    rw [Complex.normSq_apply] at ht'
    simp only [sub_im, mul_im, conj_re, conj_im, sub_re, one_re, mul_re, one_im]
    nlinarith
  have h_theta_param : analytic_chart_data_structure.domain_membership ⟨0, 1, β ∘ φ⟩ := ⟨one_pos, han.comp
    ((analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).div
      (analyticOnNhd_const.sub analyticOnNhd_id) h1) hφ, fun t ht => hm (hφ t ht)⟩
  have hp : 0 < ‖u - (starRingEnd ℂ) u₀‖ := norm_pos_iff.2 (kernel_nonzero u hu')
  have e1 := hsq u u₀
  have h_eval_pair := mul_pos hu' h₀'
  have hlt : ‖u - u₀‖ < ‖u - (starRingEnd ℂ) u₀‖ := lt_of_pow_lt_pow_left₀ 2 hp.le (by linarith)
  have hs : ‖(u - u₀) / (u - (starRingEnd ℂ) u₀)‖ < 1 := by rw [norm_div, div_lt_one hp]; exact hlt
  have h2 := main_implication_one_holds_number_theoretic_transfer g _ h_theta_param ((u - u₀) / (u - (starRingEnd ℂ) u₀)) (by simpa using hs)
  have e2 : φ 0 = u₀ := by simp [φ]
  have phi_preserves_sum_condition : φ ((u - u₀) / (u - (starRingEnd ℂ) u₀)) = u := by
    have a1 := kernel_nonzero u hu'
    simp only [φ]
    rw [div_eq_iff (h1 _ (by simpa using hs))]
    field_simp
    ring
  simp only [Function.comp, e2, phi_preserves_sum_condition, sub_zero, norm_div] at h2
  have hm0 := norm_nonneg (u - u₀)
  generalize ‖u - u₀‖ = m at *
  generalize ‖u - (starRingEnd ℂ) u₀‖ = p at *
  have bounded_rational_projection_from_linear_map : (1 + m / p) / (1 - m / p) = (p + m) / (p - m) := by
    have : p - m ≠ 0 := by linarith
    field_simp
  rw [bounded_rational_projection_from_linear_map] at h2
  refine (((hC _ (hm h₀)).2.2.2 _ (hm hu)).2 _ ?_ h2).2.1 _ ?_
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_div_iff₀ (by linarith) h_eval_pair]
    have a1 : (p + m) ^ 2 ≤ 4 * p ^ 2 := by nlinarith
    have a2 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ p - m by linarith)
    have a3 : u.im * u₀.im = (p ^ 2 - m ^ 2) / 4 := by linarith
    rw [a3]
    nlinarith

end matrix_quadratic_form_bounds.number_theoretic_transfer
