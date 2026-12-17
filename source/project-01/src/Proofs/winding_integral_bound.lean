import Proofs.cone_bound_implication_chain
import Proofs.jacobian_gram_matrix
import Proofs.log_derivative_bound
import Proofs.analytic_norm_injectivity
import Proofs.complex_torus_evaluation_bound
import Proofs.quadratic_form_identities_2
import Proofs.analytic_matrix_quadratic_forms
import Proofs.contdiff2_quadratic_smoothness
import Proofs.smooth_polynomial_evaluation_2
import Proofs.norm_quadratic_form_identities
import Proofs.weighted_potential_smoothness
import Proofs.maximum_principle_norm

noncomputable section

open MeasureTheory Metric Set

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

open jacobian_and_gram_matrices

variable {N : ℕ}

private theorem quantity_nonneg (X : ℂ → complex_vector_main_multivariable_approximation N) : 0 ≤ winding_number_integral X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem prop_j_uniform_integral_bound_proof : prop_j_ten_hypotheses_to_uniform_integral_bound := by
  intro hL hG h_weight_bound_8 h_regularization h_intro_115 finrank_mul_eq hPL _ h_degree_bound_27 N n C δ φ hφ
  obtain ⟨h, hc⟩ := h_degree_bound_27 N n C δ φ hφ
  obtain ⟨β, one_le_exp_beta, hβ⟩ := log_derivative_bound.cone_log_derivative_bound h_weight_bound_8 h_regularization finrank_mul_eq hc
  obtain ⟨A₀, hA₀⟩ := norm_sq_quadratic_form_identities.support_weight_subadditivity h_regularization C.toCone C.field h
  obtain ⟨A₁, hA₁⟩ := weighted_potential_laplacian_bounds.integral_laplacian_bound hL C.field C.degrees.1 h one_le_exp_beta
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := smooth_polynomial_evaluation.main_existence_theorem_smooth_polynomial_evaluation hL hG C.toPair h β T
  refine ⟨T', fun X c L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := analytic_norm_sq_properties.analytic_on_sphere_pos_def h_regularization hc hX
  obtain ⟨U, hu_det_bound, det_bound_divisibility, split_witness⟩ := h_intro_115 n (gram_matrix_from_jacobian C.value h L X) han
    fun z hz => hpd z (sphere_subset_closedBall hz)
  obtain ⟨hbasis, h_deriv_bound_5⟩ := evaluation_matrix_decomposition.main_bound_and_invertibility hPL hc hX hX1 det_bound_divisibility split_witness
  have hcmp := analytic_quadratic_form_inequality.cone_posdef_matrix_inequality hL hG h_weight_bound_8 hβ hX hX1 hpd hu_det_bound det_bound_divisibility split_witness
  refine ⟨weighted_sum_by_matrix U c, hT' X c L U hX hX1 hu_det_bound split_witness hcmp, hbasis, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h_deriv_bound_5 z hz
    refine ⟨h1, ?_, h2⟩
    rw [inner_product_identities_2.exact_norm_ratio_equality hPL hX (sphere_subset_closedBall hz) (split_witness z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1 (hX1 z hz)).trans (le_max_left _ _)
  · have padic_val_bound := maximum_principle_norm.norm_bound_on_closed_ball hL hG h_weight_bound_8 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1) hX1
    refine (contdiff2_regularity.integral_bound_on_unit_ball hG h hX hu_det_bound
      (fun z hz => inner_product_identities_2.norm_bound_via_matrix_inequality hPL hX (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        inner_product_identities_2.exact_norm_ratio_equality hPL hX (sphere_subset_closedBall hz) (split_witness z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1, padic_val_bound z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [quantity_nonneg X])

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
