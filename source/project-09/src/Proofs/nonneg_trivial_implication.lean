import Proofs.viscosity_solution_equiv
import Proofs.analytic_posdef_matrix
import Proofs.cone_analytic_frame_bound
import Proofs.maximum_principle_norm
import Proofs.analytic_norm_sq_certificate
import Proofs.norm_quadratic_form_identities
import Proofs.analytic_matrix_quadratic_form
import Proofs.contdiff2_inner_product
import Proofs.weighted_potential_smoothness
import Proofs.smooth_polynomial_evaluation

noncomputable section

open MeasureTheory Metric Set

namespace bounded_height_framework.main_multivariable_approximation

open matrix_constructions rank_one_correction norm_sq_certificate norm_sq_quadratic_form_identities analytic_quadratic_forms cont_diff_two_operations weighted_potential_laplacian_bounds
  diophantine_degree_bounds analytic_posdef_matrix_2 cone_frame_analytic_bound maximum_principle_norm

private theorem quantity_nonneg {N : ℕ} (X : ℂ → complex_vector_main_multivariable_approximation N) : 0 ≤ winding_number_integral X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem prop_hypothesis_chain_f_trivial_implication : prop_f_hypothesis_chain := by
  intro hL hG h_weight_bound_3 h_regularization _ h_intro_47 h_degree_bound_11 finrank_mul_eq N n C δ φ hφ
  obtain ⟨R, e, σ, c, hc⟩ := h_degree_bound_11 N n C δ φ hφ
  obtain ⟨β, one_le_exp_beta, hβ⟩ := cone_log_derivative_bound h_weight_bound_3 h_regularization finrank_mul_eq hc
  obtain ⟨A₀, hA₀⟩ := quadratic_form_bounded_on_cone h_regularization C.toCone σ c
  obtain ⟨A₁, hA₁⟩ := integral_laplacian_bound hL σ hc.1 c one_le_exp_beta
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := main_existence_bound_complex_polynomial_smoothness (C := C.toCone) hL hG σ c β T
  refine ⟨T', fun X B L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := analytic_posdef_matrix hc hX hX1
  obtain ⟨U, hu_det_bound, det_bound_divisibility, split_witness⟩ := h_intro_47 n (conjugated_product_matrix σ c L X) han hpd
  obtain ⟨hframe, h_deriv_bound_7⟩ := analytic_bound_on_unit_ball h_regularization hc hX hX1 hu_det_bound det_bound_divisibility split_witness
  have hσ := eval_sigma_bound_under_certificate h_regularization hc
  have hcmp := cone_posdef_matrix_inequality (C := C.toCone) hL hG h_weight_bound_3 hβ hX hX1
    (fun z hz => matrix_pos_def_from_certificate h_regularization hc hX hz) hu_det_bound det_bound_divisibility split_witness
  refine ⟨matrix_vector_apply_matrix_constructions U B, hT' X B L U hX hX1 hu_det_bound split_witness hcmp, hframe, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h_deriv_bound_7 z hz
    refine ⟨h1, ?_, h2⟩
    rw [exact_norm_ratio_equality c hσ h_regularization hX.1 (sphere_subset_closedBall hz) (split_witness z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1.1 (hX1 z hz)).trans (le_max_left _ _)
  · have padic_val_bound := norm_bound_on_closed_ball hL hG h_weight_bound_3 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1.1) hX1
    refine (integral_bound_on_unit_ball hG c hX hu_det_bound
      (fun z hz => norm_bound_from_matrix_inequality c hσ h_regularization hX.1 (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        exact_norm_ratio_equality c hσ h_regularization hX.1 (sphere_subset_closedBall hz) (split_witness z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1.1, padic_val_bound z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [quantity_nonneg X])

end bounded_height_framework.main_multivariable_approximation
