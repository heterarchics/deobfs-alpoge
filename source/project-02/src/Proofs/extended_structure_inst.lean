import Proofs.analytic_frame_families
namespace bounded_height_framework.algebraic_independence_bounding

theorem instance_transcendence_main_implications_4 : theorem_yielding_extended_structure := fun orbit_separation hD hT h_divides h_finite_dim h_product_bound_6 polynomial_evaluation_main_result hK =>
  { todefining_structure := hK
    base_degree_dominates_2 := fun hC => multiplicative_families_and_complexity.bounded_valuation_exists_multiplicative_families_and_complexity h_product_bound_6 hC
    zero := fun hC => multiplicative_families_and_complexity.zero_is_cohomologous hT hK hC
    one := fun hC => multiplicative_families_and_complexity.one_is_cohomologous hT hK hC
    nat := fun hC pairwise_sup_bound => multiplicative_families_and_complexity.nat_valued_function_is_cocycle hT hK hC pairwise_sup_bound
    sub := fun hC hφ hψ => multiplicative_families_and_complexity.cocycle_sub_is_cocycle hT hK hC hφ hψ
    div := fun hC hφ hψ => multiplicative_families_and_complexity.cocycle_div_is_cocycle hT hK hC hφ hψ
    smul := fun hC ha hφ => multiplicative_families_and_complexity.scalar_mul_cocycle_is_cocycle hT hK hC ha hφ
    pow := fun hC hφ pairwise_sup_bound => multiplicative_families_and_complexity.pow_nat_of_multiplicative hD hT hK h_divides hC hφ pairwise_sup_bound
    zpow := fun hC hφ pairwise_sup_bound => multiplicative_families_and_complexity.pow_int_of_multiplicative hD hT hK h_divides hC hφ pairwise_sup_bound
    sum := fun hC left_kernel_of_one_minus_eps hφ => multiplicative_families_and_complexity.sum_of_multiplicative_family hD hT hK h_divides hC left_kernel_of_one_minus_eps hφ
    prod := fun hC left_kernel_of_one_minus_eps hφ => multiplicative_families_and_complexity.prod_of_multiplicative_family hD hT hK h_divides hC left_kernel_of_one_minus_eps hφ
    q_cross_term := fun hC cubic_expansion_param hφ hψ hy => multiplicative_families_and_complexity.aeval_of_multiplicative_pair hD hT hK h_divides hC cubic_expansion_param hφ hψ hy
    h_zero_result := fun e hC cartan_element_bracket_action hb h => multiplicative_families_and_complexity.existence_transfer_principle hK e hC cartan_element_bracket_action hb h
    h_congr := fun e hC cartan_element_bracket_action hb h => multiplicative_families_and_complexity.universal_transfer_principle hD hK e hC cartan_element_bracket_action hb h
    shift_deriv := fun hC hX hφ => multiplicative_families_and_complexity.frame_derivative_preserves_condition hD hT hK h_divides h_finite_dim h_product_bound_6 polynomial_evaluation_main_result hC hX hφ
    h_fn_construction := fun e hC cartan_element_bracket_action hb h => multiplicative_families_and_complexity.existence_from_frame_condition hD hK orbit_separation h_finite_dim e hC cartan_element_bracket_action hb h
    indep := fun hC left_kernel_of_one_minus_eps hφ => multiplicative_families_and_complexity.linear_independence_of_family hD hT hK h_divides hC left_kernel_of_one_minus_eps hφ
    span := fun hC left_kernel_of_one_minus_eps hφ hψ => multiplicative_families_and_complexity.psi_in_span_of_phi hD hT hK h_divides hC left_kernel_of_one_minus_eps hφ hψ }

end bounded_height_framework.algebraic_independence_bounding

