import Proofs.witt_vector_filtration_3

namespace bounded_height_framework_2.witt_vector_valuation_filtration

theorem main_result_witt_vector_valuation_filtration_3_3 (chain : ideal_membership_prop) (mono : weighted_bound_monotonicity) (main_shift_equals_coeff_one : shift_equals_coeff_one)
    (change : finsupp_weight_graded_submodule) (weight : power_tower_sum_expansion) (degree : valuation_sum_formula_prop) (normalized_weyl_element : monotone_in_k_prop_witt_vector_valuation_filtration_3_2)
    (main_result_57 : gauss_norm_submodule) (h_finsupp_reindex : finsupp_domain_reindex) (top : witt_vector_norm_bound) (std_index_map : prime_decomposition_bound)
    (codimension_irreducible_component_dimension_3 : main_theorem_part3_statement) (modified_energy_functional : witt_vector_ideal_bounds) (inverse : main_theorem_part5_statement) (reduce_to_single_pivot : witt_bound_monotonicity)
    (shift : main_theorem_part7_hypotheses) (step : witt_filtration_norm_bounds) (main_contradiction_circuit_complexity_encoding : witt_vector_power_index_bound) (iterate_lift_bounded : power_bound_inequalities_2) :
    main_theorem_implication_witt_vector_valuation_filtration_3_3 := by
  intro span linear computable_pred_degree_bounded normal fin2_decompose pair_generator G hG
  have inv := inverse span
  exact iterate_lift_bounded chain span weight main_result_57 h_finsupp_reindex degree
    (step span computable_pred_degree_bounded weight (top span normal mono weight h_finsupp_reindex)
      (modified_energy_functional span linear computable_pred_degree_bounded pair_generator weight (std_index_map span fin2_decompose normalized_weyl_element weight)
        (codimension_irreducible_component_dimension_3 span linear change))
      (reduce_to_single_pivot span linear change inv))
    (shift span linear main_shift_equals_coeff_one weight inv) G (main_contradiction_circuit_complexity_encoding span degree G hG)

end bounded_height_framework_2.witt_vector_valuation_filtration
