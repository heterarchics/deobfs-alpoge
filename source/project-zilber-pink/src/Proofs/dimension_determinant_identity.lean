import Proofs.shimura_period_map
import Proofs.symmetric_matrix_determinant
import Proofs.matrix_entrywise_bounds

set_option autoImplicit false
namespace automorphic_transfer_framework.analytic_matrix_symplectic.automorphic_data_structure_automorphic_equivariance_bounds
open Matrix Complex

theorem dimension_and_determinant_identity_holds : dimension_and_determinant_identity := fun _ _ => symmetric_matrix_linear_map_determinant
theorem rational_theta_series : growth_bound_analytic_matrix_symplectic := fun g M => by
  obtain ⟨C, c0, h⟩ := theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure.polynomial_growth_bound_on_quadratic_forms g
  refine ⟨C ^ g, g, fun τ t => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_⟩
  have := h τ (1 + ∑ i, ∑ j, |matrix_quadratic_form_bounds.cast_to_complex τ i j|) (fun i => (((c i : ℕ) : ℚ) / M : ℚ)) (le_add_of_nonneg_right (by positivity))
    (product_upper_set t.2 (by positivity) (by
      rw [Fintype.sum_sum_type]
      refine le_add_of_nonneg_of_le zero_le_one (le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun i _ => ?_))
      rw [Fintype.sum_sum_type]
      exact le_add_of_le_of_nonneg le_rfl (by positivity)))
  rw [← mul_pow]
  simpa only [theta_series_lie_algebra.theta_series_sum_theta_series_lie_algebra, matrix_quadratic_form_bounds.rational_theta_series, matrix_quadratic_form_bounds.coefficient_true_branch, ofReal_ratCast] using this

end automorphic_transfer_framework.analytic_matrix_symplectic.automorphic_data_structure_automorphic_equivariance_bounds
