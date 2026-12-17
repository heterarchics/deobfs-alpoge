import Proofs.diophantine_approximation_2
section

namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
def composite_function_stage1 (good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (w_complexity : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  iteration_complexity_parameter (subspace_theorem_parameter good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn) C₃ C₇ Cₛ w_complexity

def composite_function_stage2 (good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (w_complexity h_aux_map : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  complexity_bound_formula_polynomial_system_degree_bounds (composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity) h_aux_map

theorem diophantine_representation_main {good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {w_complexity : ℕ → ℕ}
    (hH : main_height_bound_statement_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (h_step_bound : main_theorem_part1_polynomial_system_degree_bounds) (h_param_6 : main_theorem_part2_polynomial_system_degree_bounds) (h₁ :
        diophantine_approximation_existence_polynomial_system_degree_bounds) (h₃ : log_product_bound_property C₃)
    (h₄ : lattice_reduction_bound_property aux_param_fn) (hCB : determinant_multiplicative_property) (h_mult_jacobian : determinant_valuation_bound_polynomial_system_degree_bounds_2) (h_mul_le_7 :
        determinant_ultrametric_bound_polynomial_system_degree_bounds_2)
    (log_height_bound_4 : minor_orthogonality_existence) (h₇ : span_equality_bound C₇) (h_poly_identity : submodule_height_bound_polynomial_system_degree_bounds) (hN :
        orthogonal_vector_height_bound_polynomial_system_degree_bounds_2) (hS : scaling_existence_polynomial_system_degree_bounds Cₛ)
    (hP : integral_scaling_existence_polynomial_system_degree_bounds w_complexity) : orthogonal_constant_function (composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity) :=
  h_param_6 _ C₃ C₇ Cₛ w_complexity h₁ h₃ h₇ h_poly_identity hN hS hP (h_step_bound good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn hH h₃ h₄ hCB h_mult_jacobian h_mul_le_7 log_height_bound_4)

theorem diophantine_representation_extended {good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {w_complexity h_aux_map : ℕ → ℕ}
    (hH : main_height_bound_statement_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (h_step_bound : main_theorem_part1_polynomial_system_degree_bounds) (h_param_6 : main_theorem_part2_polynomial_system_degree_bounds) (h₁ :
        diophantine_approximation_existence_polynomial_system_degree_bounds) (h₃ : log_product_bound_property C₃)
    (h₄ : lattice_reduction_bound_property aux_param_fn) (hCB : determinant_multiplicative_property) (h_mult_jacobian : determinant_valuation_bound_polynomial_system_degree_bounds_2) (h_mul_le_7 :
        determinant_ultrametric_bound_polynomial_system_degree_bounds_2)
    (log_height_bound_4 : minor_orthogonality_existence) (h₇ : span_equality_bound C₇) (h_poly_identity : submodule_height_bound_polynomial_system_degree_bounds) (hN :
        orthogonal_vector_height_bound_polynomial_system_degree_bounds_2) (hS : scaling_existence_polynomial_system_degree_bounds Cₛ)
    (hP : integral_scaling_existence_polynomial_system_degree_bounds w_complexity) (hQ : main_theorem_part3) (hG : galois_extension_discriminant_bound_polynomial_system_degree_bounds h_aux_map) (hB :
        height_invariant_under_ring_hom_polynomial_system_degree_bounds_2)
    (hGH : height_invariant_under_automorphism_polynomial_system_degree_bounds_2) (hT : integer_orthogonal_vector_bound_polynomial_system_degree_bounds_2) : integer_orthogonal_constant_function (composite_function_stage2 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity
        h_aux_map) :=
  hQ _ h_aux_map (diophantine_representation_main hH h_step_bound h_param_6 h₁ h₃ h₄ hCB h_mult_jacobian h_mul_le_7 log_height_bound_4 h₇ h_poly_identity hN hS hP) hG hB hGH hT

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
