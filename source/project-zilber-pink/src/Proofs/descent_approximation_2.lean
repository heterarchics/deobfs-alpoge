import Proofs.descent_approximation_framework_2
import Proofs.growth_bound_predicates_2
import Proofs.height_reduction_step
import Proofs.descent_approx_framework
import Proofs.diophantine_approx_transfer_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open Matrix Complex
open W hiding universal_tuple_predicate exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open matrix_determinant_diophantine_approximation hiding joint_property_prop subring_sup_etale_patching existence_of_galois_span_family linear_independence_span_bound goal_g transfer_of_structure_between_domains
theorem main_result_descent_approximation_framework (main_prop_holds_height_reduction : fast_growing_bounds_algebraic.W.height_reduction.main_prop_statement_height_reduction) (hTR : lie_algebra_padic_definitions) (k_div_r_nonneg : domain_regular_axiom) (hFI : isomorphism_existence) (h_nonneg_product_13 : number_field_height_bounds_2) (hBC : def_descent_approximation_framework_2) (hHK : def_descent_approximation_framework_3) : hypothesis_c_descent_approximation_framework := fun D₀ y₀ t₀ c n => .up (.search_step_with_A (j := 892)
  ((main_result_assembly_descent_approximation_framework hTR k_div_r_nonneg hFI h_nonneg_product_13 hBC hHK D₀ y₀ t₀ c n).imp fun _ ⟨τ, h⟩ => .intro τ (b := ⟨fun _ _ => trivial⟩) h) fun R _ s =>
  ⟨fast_growing_bounds_algebraic.A 892 R, le_refl (fast_growing_bounds_algebraic.A 892 R), .intro () (b := ⟨fun _ _ => trivial⟩) ⟨trivial, fun D ι X t a l b e B Z k f kappa_injective hf i =>
    fast_growing_bounds_algebraic.W.height_reduction.growth_bound_property_result main_prop_holds_height_reduction (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.property_iff.1 s.1.1.1) s.2.1 hBC hHK c (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.sigma_invariant.1 s.1.2.1) (fun i => fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.matrix_denominator_iff.1 (s.1.2.2 i))
      D ι X t a l b e i B Z k f kappa_injective hf⟩⟩)
end almost_complex_lattice_automorphic.descent_approximation_framework
