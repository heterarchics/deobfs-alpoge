module
public import Proofs.p_adic_lattice_points

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds

theorem main_hypothesis_chain_e_from_ten_assumptions (h_denominator : rational_denominator_nonunit) (h_coeff_valuation : main_implication_1_polynomial_coefficient_valuation_bounds)
    (h_intro_48 : main_implication_2_polynomial_coefficient_valuation_bounds) (intro_hypothesis_2 : distance_structure_power_of_two_bounds) (h_size_param : main_implication_3_polynomial_coefficient_valuation_bounds)
    (h_intro_var_6 : matrix_action_triple_index_compat) (h_galois_fixed_in_field : galois_fixed_implies_in_field) (h_good_element : galois_fixed_implies_algebraic_integrality)
    (h_root_intro : log_polynomial_growth_bound) (coeff_sum_log_mono : coefficient_sum_log_monotonicity) : main_hypothesis_chain_e :=
  fun derivation_bound h_intro_param_3 => coeff_sum_log_mono derivation_bound h_intro_param_3 (h_intro_48 h_denominator (h_coeff_valuation h_denominator)) (h_size_param intro_hypothesis_2)
    (h_good_element h_galois_fixed_in_field h_intro_var_6) h_root_intro

end valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds
