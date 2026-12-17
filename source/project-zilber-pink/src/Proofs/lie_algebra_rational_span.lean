import Proofs.lifted_set_symplectic
import Proofs.lie_algebra_rational_span_2
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)

theorem lie_algebra_rational_span_from_monoid_structure (mon : theta_series_lie_algebra.good_uniformization_hypotheses.existence_of_good_structure) : lie_algebra_rational_span_condition := by
  intro g r d e _ _ h S Γ C hc cn hm hP hC
  have key := mon g r d e h S Γ ⟨hc, cn, hP, hm, fun β hβ => ?_⟩
  · obtain ⟨𝔩, 𝔫, H⟩ := key
    exact ⟨𝔩, fun p hp q hq => ((H.top_divides_y0 _ ⟨q, hq, rfl⟩).2.1 ⟨p, hp, rfl⟩).2, H.span⟩
  obtain ⟨C', hC'⟩ := hβ.to_witness
  refine ⟨|C| * (1 + |C'|), fun u hu i j => ?_⟩
  have hy : 0 < u.im := hu
  have a0 := abs_nonneg C'
  have a1 : C' * Real.exp (C' * u.im) ≤ Real.exp ((1 + |C'|) * (1 + u.im)) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show |C'| + |C'| * u.im ≤ _ by nlinarith))
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [le_abs_self C', Real.add_one_le_exp |C'|])
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) hy.le)) (Real.exp_pos _).le (Real.exp_pos _).le
  have a2 : 0 < ‖eval (β u).1 h‖ := norm_pos_iff.2 (hc.mem _ (hβ.mem u hu)).1
  refine (hC _ (hβ.mem u hu) _ (by nlinarith) ((hC' u hu).1.trans a1) ?_ i j).trans ?_
  · rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ a2 ((hC' u hu).2.trans a1)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
