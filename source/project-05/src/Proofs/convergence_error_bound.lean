module
public import Proofs.squarefree_gap_sums
public import Proofs.convergence_error_bound_2

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

theorem convergence_with_error_bound_from_many_hypotheses {c : ℕ → ℕ → ℕ} (hc : binomial_product_bound c)
    (h_approximation_3 : q_bound_by_x_squared_2) (h_divisor_bound : divisor_count_reciprocal_sq_bounds) (h_bilinear_bound_2 : squarefree_factorization_2)
    (div_mod_filter_bounds_2 : div_mod_filter_bounds) (h_2 : subset_product_inequality) (h_intro_var_12 : exponential_bound_lower_estimates)
    (h_transfer_property : squarefree_run_length_bound_squarefree_gap_density_2) (shift_counting_bound : squarefree_shift_counting_bound) (hInv : reciprocal_sq_tail_bound)
    (h_local_global : local_implies_global_count) (initial_approx_exists : periodic_filter_card)
    (pred_periodic : pred_periodic_factorial_sq) (h_theta_diff : squarefree_gap_characterization) (h_step_bound : first_squarefree_gap_spec)
    (h_intro_vars : inverse_squares_bounds) (squarefree_density_bound_3 : squarefree_density_bound) (h_param_13 : implies_radical_bounded)
    (q_exists : squarefree_infinity) (h_intro_var : implies_sum_decomposition) (squarefree_gap_bounds_2 : squarefree_gap_bounds)
    (weighted_sum_bounds_3 : weighted_sum_bounds_2) (intro_param_2 : cauchy_sequence_converges_equal_sums_powers_main) :
    convergence_with_error_bound c := by
  have h_applied_12 := h_param_13 h_transfer_property
  have h_composition := h_local_global c (h_intro_var_12 c (h_approximation_3 c hc h_divisor_bound h_bilinear_bound_2 div_mod_filter_bounds_2 h_2) h_transfer_property shift_counting_bound hInv)
  have h_inv_applied := weighted_sum_bounds_3 c (h_intro_var q_exists h_applied_12) (squarefree_gap_bounds_2 c h_composition h_step_bound h_applied_12 hInv)
    (squarefree_density_bound_3 initial_approx_exists pred_periodic (h_theta_diff h_step_bound h_intro_vars))
  intro a A hA hAa
  exact intro_param_2 (power_sum_of_squarefree_gaps A) (composite_arithmetic_expression c a) fun j N N' h₁ h₂ => h_inv_applied a A hA hAa j N N' h₁ h₂

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
