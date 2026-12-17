import Proofs.quadratic_form_matrix_cast
import Proofs.growth_bound_predicates_2
import Proofs.metric_decomp_properties
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open Metric
theorem polynomial_bound_property_matrix_determinant_diophantine_approximation_3 : polynomial_bound_property_matrix_determinant_diophantine_approximation_2 := by
  unfold polynomial_bound_property_matrix_determinant_diophantine_approximation_2 generic_parametric_bound_scheme
  intro N
  refine ⟨(N * N + N + 1) + (N * N + N + 8) + (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)), ?_⟩
  intro D X hn hS hX M Z y hT
  have h_log_height_nonneg_3 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_z_nonneg : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ X + Z + 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := reduced_basis_bound N D X hn hS hX Z y hT
    exact ⟨P, fun i => (hP i).trans (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · intro γ hγ kernel_nonzero h3
    have moller_character_formula : 0 ≤ coercion_difference D y (multiplicative_action_instance γ y) := skew_form_nonneg D hT.1 _
    constructor
    · have h := lower_bound_on_diophantine_approx N D X hn hS hX M Z y hT γ hγ kernel_nonzero h3
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1b (Nat.le_add_left _ _)) moller_character_formula)
    · have h := gamma_order_polynomial_bound N D X hn hS hX M Z y hT γ hγ kernel_nonzero
      refine h.trans ?_
      have h_deriv_ext_alg_closed : (1 : ℝ) ≤ 1 + coercion_difference D y (multiplicative_action_instance γ y) := by linarith
      exact mul_le_mul (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ h_deriv_ext_alg_closed (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) (by positivity) (by positivity)
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
