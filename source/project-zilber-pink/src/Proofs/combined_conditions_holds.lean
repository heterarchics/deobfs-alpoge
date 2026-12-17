import Proofs.kernel_bilinear_packing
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
open MeasureTheory Metric
theorem combined_conditions_two_holds : combined_conditions_2 := by
  intro k_div_r_nonneg ackermann_growth n_param_2 n
  obtain ⟨c₀, hc₀, hN⟩ := ackermann_growth n
  set LT_condition_structure : ℝ := 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n with hCf
  refine ⟨c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈LT_condition_structure⌉₊, by omega, ?_⟩
  apply covering_sum_bound k_div_r_nonneg n_param_2 n c₀ _ hc₀
    (fun D hD x hx y hy => ⟨(hN D hD x hx y hy).1, (hN D hD x hx y hy).2.1, (hN D hD x hx y hy).2.2.2.1⟩)
    (by omega) (by omega) (by omega) (by omega)
  have h1 := Nat.le_ceil LT_condition_structure
  have h2 : ((⌈LT_condition_structure⌉₊ : ℕ) : ℝ) ≤ ((c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈LT_condition_structure⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  linarith
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
