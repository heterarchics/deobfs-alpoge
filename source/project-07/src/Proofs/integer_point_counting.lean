module
public import Proofs.bivariate_poly_degree_bounds

@[expose] public section

namespace bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations

theorem integer_point_counting_bound_from_shift_properties (V : ℕ → ℕ) (bound : bounded_counting_function V) (shift_eval_identity_conclusion : shift_eval_identity_bivariate_poly_degree_shift)
    (shift_preserves_degree_bound_bivariate_poly_degree_shift_2 : shift_preserves_degree_bound_bivariate_poly_degree_shift_3) (h_shift_equiv : shift_ring_equiv) (shift_preserves_g_property_holds : shift_invariance)
    (aeval_eval2_corollary : aeval_eval_composition) (total_degree_bound_holds : bivariate_expansion) (ker_eval_power_saturation : mv_encoding_krull_dim)
    (h_val_subring : valuation_subrings_derivations) (h_shift_point : shift_by_point_2) : integer_point_counting_bound V :=
  h_shift_point V bound shift_eval_identity_conclusion shift_preserves_degree_bound_bivariate_poly_degree_shift_2 h_shift_equiv shift_preserves_g_property_holds aeval_eval2_corollary total_degree_bound_holds ker_eval_power_saturation h_val_subring

theorem subpolynomial_integer_zero_count_from_shift_properties (V : ℕ → ℕ) (bound : bounded_counting_function V) (shift_eval_identity_conclusion : shift_eval_identity_bivariate_poly_degree_shift)
    (shift_preserves_degree_bound_bivariate_poly_degree_shift_2 : shift_preserves_degree_bound_bivariate_poly_degree_shift_3) (h_shift_equiv : shift_ring_equiv) (shift_preserves_g_property_holds : shift_invariance)
    (aeval_eval2_corollary : aeval_eval_composition) (total_degree_bound_holds : bivariate_expansion) (ker_eval_power_saturation : mv_encoding_krull_dim)
    (h_val_subring : valuation_subrings_derivations) (h_shift_point : shift_by_point_2) (conditional_consequences_of_existence_holds : property_transfer_to_2) :
    subpolynomial_integer_zero_count :=
  conditional_consequences_of_existence_holds V (integer_point_counting_bound_from_shift_properties V bound shift_eval_identity_conclusion shift_preserves_degree_bound_bivariate_poly_degree_shift_2 h_shift_equiv shift_preserves_g_property_holds aeval_eval2_corollary
    total_degree_bound_holds ker_eval_power_saturation h_val_subring h_shift_point)

theorem bounded_counting_property_from_hypotheses (V : ℕ → ℕ) (bound : bounded_counting_function V) (aeval_eval2_corollary : aeval_eval_composition)
    (total_degree_bound_holds : bivariate_expansion) (ker_eval_power_saturation : mv_encoding_krull_dim) (h_val_subring : constant_factorization_degree_condition)
    (h_bounded_count : bounded_count_from_hypotheses) : bounded_counting_property_bivariate_poly_degree_shift V :=
  h_bounded_count V bound aeval_eval2_corollary total_degree_bound_holds ker_eval_power_saturation h_val_subring

theorem subpolynomial_real_zero_count_bivariate_poly_degree_shift_2 (V : ℕ → ℕ) (bound : bounded_counting_function V) (aeval_eval2_corollary : aeval_eval_composition)
    (total_degree_bound_holds : bivariate_expansion) (ker_eval_power_saturation : mv_encoding_krull_dim) (h_val_subring : constant_factorization_degree_condition)
    (h_bounded_count : bounded_count_from_hypotheses) (conditional_consequences_of_existence_holds : property_transfer_to) : teichmuller_eval_continuity :=
  conditional_consequences_of_existence_holds V (bounded_counting_property_from_hypotheses V bound aeval_eval2_corollary total_degree_bound_holds ker_eval_power_saturation h_val_subring h_bounded_count)

end bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
