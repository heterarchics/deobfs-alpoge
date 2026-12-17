module
public import Proofs.periodic_auxiliary_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem

theorem main_result_from_hypotheses_period_pair_main_theorem (height_with_unity_prepended : iterated_deriv_directional_period_pair_main_theorem) (h_analyticity_lattice : analyticity_away_from_lattice_period_pair_main_theorem_3)
    (h_intro_param_7 : lattice_avoidance_condition) (h_cauchy_bound : cauchy_derivative_bound_period_pair_main_theorem_3) (main_bound_impl : main_bound_implication_period_pair_main_theorem)
    (h_intro_var_6 : periodicity_of_G) (h_param_15 : matrix_imaginary_part_cardinality_helpers) (h_last_intro_3 : factorization_implication)
    (h_tower_param : main_hypothesis_bundle_set_a) (key_exponential_bound_2 : key_exponential_bound) (h_factorial_bound_2 : factorial_sum_bound)
    (h_3 : main_hypothesis_bundle_set_b) (h_main_implication_3 : main_hypothesis_bundle_set_c) : exponential_bounds :=
  fun h_intro_var_18 h_extra_46 h_arg h_lambda_2 =>
    h_main_implication_3 height_with_unity_prepended h_analyticity_lattice h_intro_param_7 h_lambda_2 (h_param_15 h_intro_var_6) key_exponential_bound_2
      (h_3 (main_bound_impl h_intro_var_18 h_extra_46) (h_param_15 h_intro_var_6) (h_last_intro_3 h_intro_param_7) (h_tower_param h_analyticity_lattice h_intro_param_7 h_cauchy_bound)
        h_factorial_bound_2) h_arg

end valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem
