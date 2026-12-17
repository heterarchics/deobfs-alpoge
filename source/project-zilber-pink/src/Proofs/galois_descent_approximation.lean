import Proofs.analytic_diophantine_approx
import Proofs.theta_approximation_descent
set_option autoImplicit false
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.theta_approximation_and_galois_descent

theorem norm_bound_via_real_span : heat_kernel_expansion := fun _ L f B hf hb => polynomial_approximation_analytic L f B hf hb

theorem one_2 : column_operation_step := fun n K => by
  obtain ⟨m0, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := main_inequality_bound_quadratic_form_packing_bounds n K
  obtain ⟨p, h1, h2, h3⟩ := identity_matrix_action_frame_homomorphism_existence n K (trace_JAJA m0) m1 double_poly_map ad_J_is_idempotent_cubed galois_division_valuation
  refine ⟨p, h1, h2, fun g B hd h0 hb z hz hr => ?_⟩
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hb 0 (by simp) (by simp; positivity))
  have hq : ((((n + K + 9) ^ 2) ^ (n + K + 9) ^ 2 : ℕ) : ℝ) ^ 13 ≤ (iterated_power_tower_bounded_height_finiteness 3 (n + K + 9) : ℕ) := by
    rw [← Nat.cast_pow, Nat.cast_le]; exact rational_num_bound (by omega)
  obtain ⟨h4, h5⟩ := h3 g B hd.differentiableOn h0 hb z hz hr
  exact ⟨h4.trans (mul_le_mul_of_nonneg_right hq hB),
    h5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hB) (Real.exp_pos _).le)⟩

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.theta_approximation_and_galois_descent
