import Proofs.analytic_equiv_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)

theorem conic_inequality (R r m p M kronecker_delta_index wt : ℝ) (hr : 0 ≤ r) (hR : r < R) (hm : 0 ≤ m) (hp : 0 < p) (h0 : 0 < kronecker_delta_index) (ht : 0 < wt)
    (h1 : m * R ≤ p * r) (h2 : p ^ 2 - m ^ 2 = 4 * (kronecker_delta_index * wt)) (h3 : 2 * M ≤ p + m) (hM : M = kronecker_delta_index) :
    kronecker_delta_index * (R - r) ≤ wt * (R + r) := by
  subst hM
  have e1 : (p + m) * (R - r) ≤ (p - m) * (R + r) := by nlinarith
  have e2 : (2 * M) ^ 2 ≤ (p + m) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have phi_preserves_sum_condition : (p + m) ^ 2 * (R - r) ≤ 4 * (M * wt) * (R + r) := by
    rw [← h2]
    have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ p + m by positivity)
    nlinarith
  have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_right e2 (show 0 ≤ R - r by linarith)
  have bounded_height_and_index_main_implication : (4 * M) * (M * (R - r)) ≤ (4 * M) * (wt * (R + r)) := by nlinarith
  exact le_of_mul_le_mul_left bounded_height_and_index_main_implication (by positivity)

theorem imaginary_part_inequality : imaginary_part_inequality_2 := by
  intro f c R hd hm t ht
  have hR : 0 < R := pos_of_mem_ball ht
  have hc : c ∈ ball c R := mem_ball_self hR
  have h0 : 0 < (f c).im := hm hc
  have kernel_nonzero : ∀ u ∈ ball c R, f u - (starRingEnd ℂ) (f c) ≠ 0 := by
    intro u hu e
    have h1 : 0 < (f u).im := hm hu
    have := congrArg Complex.im e
    simp at this
    linarith
  have hsq : ∀ z : ℂ, ‖z - (starRingEnd ℂ) (f c)‖ ^ 2 - ‖z - f c‖ ^ 2 = 4 * ((f c).im * z.im) := by
    intro z
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have hw := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (f := fun u => (f u - f c) / (f u - (starRingEnd ℂ) (f c))) (c := c) (R₁ := R) (R₂ := 1)
    ((hd.sub_const _).div (hd.sub_const _) kernel_nonzero) (fun u hu => by
      have h1 : 0 < (f u).im := hm hu
      simp only [sub_self, zero_div, mem_closedBall, dist_zero_right, norm_div]
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have := hsq (f u)
      nlinarith [mul_pos h0 h1]) ht
  have hp : 0 < ‖f t - (starRingEnd ℂ) (f c)‖ := norm_pos_iff.2 (kernel_nonzero t ht)
  simp only [sub_self, zero_div, dist_zero_right, norm_div, dist_eq_norm, sub_zero] at hw
  have h1 : ‖f t - f c‖ * R ≤ ‖f t - (starRingEnd ℂ) (f c)‖ * ‖t - c‖ := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hp hR] at hw
    linarith
  have height_of_finite_family_nonneg : 0 < (f t).im := hm ht
  have hr : ‖t - c‖ < R := by simpa [dist_eq_norm] using ht
  have a1 := Complex.abs_im_le_norm (f t - (starRingEnd ℂ) (f c))
  have a2 := Complex.abs_im_le_norm (f t - f c)
  simp only [sub_im, conj_im] at a1 a2
  have a3 := abs_le.1 a1
  have a_le_t_minus_invR_times_J_with_Q := abs_le.1 a2
  exact ⟨conic_inequality R _ _ _ _ _ _ (norm_nonneg _) hr (norm_nonneg _) hp h0 height_of_finite_family_nonneg h1 (hsq _) (by linarith) rfl,
    conic_inequality R _ _ _ _ _ _ (norm_nonneg _) hr (norm_nonneg _) hp height_of_finite_family_nonneg h0 h1 (by rw [hsq, mul_comm (f c).im])
      (by linarith) rfl⟩

end matrix_quadratic_form_bounds.number_theoretic_transfer
