module
public import Proofs.formal_group_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem hasse_bound_algebraicity_from_degree_bounds (h_intro_var_20 : degree_bound_sum_difference_valuation_height_bounds_5_2) (hSub : multiplicative_degree_identity)
    (symplectic_faithful : uniform_rational_bound) (transfer_equiv : trace_formula_mod_p) (h_bounded : main_theorem_implication_chain_valuation_height_bounds_5_4) : hasse_bound_and_algebraicity :=
  h_bounded h_intro_var_20 hSub symplectic_faithful transfer_equiv

theorem hasse_bound_local_full (h_intro_var_20 : degree_bound_sum_difference_valuation_height_bounds_5_2) (hSub : multiplicative_degree_identity)
    (symplectic_faithful : uniform_rational_bound) (transfer_equiv : trace_formula_mod_p) (h_bounded : main_theorem_implication_chain_valuation_height_bounds_5_4) (volume_zero : bad_reduction_case)
    (h_bound_25 : hasse_full_implication) : hasse_bound_local :=
  h_bound_25 (hasse_bound_algebraicity_from_degree_bounds h_intro_var_20 hSub symplectic_faithful transfer_equiv h_bounded) volume_zero

theorem hasse_implies_divisor_bound_valuation_height_bounds_5_2 (h_bound_25 : hasse_bound_local) (h_intro_var_2_2 : local_implies_global_coefficient) :
    local_root_bounds_and_continuity :=
  h_intro_var_2_2 h_bound_25

theorem coefficient_divisibility_from_formal_group (h_intro_var_4 : formal_group_existence_uniqueness) (h_bound_mono_exp : coefficient_divisibility_implication) : coefficient_divisibility_prop :=
  h_bound_mono_exp h_intro_var_4

theorem exponential_implies_integrality_valuation_height_bounds_5_2 (h_intro_var_4 : formal_group_existence_uniqueness) (h_third_point : existence_of_third_point)
    (hAdd : formal_series_sum_negation) (h_mem_3 : transcendental_polar_existence) (h_intro_7 : polar_sum_zero)
    (h_intro_var_20 : degree_bound_sum_difference_valuation_height_bounds_5_2) (hSub : multiplicative_degree_identity) (symplectic_faithful : uniform_rational_bound)
    (transfer_equiv : trace_formula_mod_p) (h_bounded : main_theorem_implication_chain_valuation_height_bounds_5_4) (volume_zero : bad_reduction_case) (h_bound_mono_exp : coefficient_divisibility_implication)
    (hType : main_chain_of_implications_valuation_height_bounds_5) : exponential_implies_integrality_valuation_height_bounds_5_3 :=
  hType h_third_point hAdd h_mem_3 h_intro_7 (hasse_bound_algebraicity_from_degree_bounds h_intro_var_20 hSub symplectic_faithful transfer_equiv h_bounded) volume_zero
    (coefficient_divisibility_from_formal_group h_intro_var_4 h_bound_mono_exp)

theorem existence_of_formal_exponential_valuation_height_bounds_5_2 (h_intro_var_4 : formal_group_existence_uniqueness) (h_third_point : existence_of_third_point)
    (hAdd : formal_series_sum_negation) (hs_component : coefficient_agreement_iff) (h_mem_3 : transcendental_polar_existence)
    (h_intro_7 : polar_sum_zero) (h_intro_var_20 : degree_bound_sum_difference_valuation_height_bounds_5_2) (hSub : multiplicative_degree_identity)
    (symplectic_faithful : uniform_rational_bound) (transfer_equiv : trace_formula_mod_p) (h_bounded : main_theorem_implication_chain_valuation_height_bounds_5_4) (volume_zero : bad_reduction_case)
    (h_bound_mono_exp : coefficient_divisibility_implication) (hType : main_chain_of_implications_valuation_height_bounds_5) (h_q_series_height : existence_implication_chain) : existence_of_formal_exponential_valuation_height_bounds_5_4 :=
  h_q_series_height h_intro_var_4 hs_component
    (exponential_implies_integrality_valuation_height_bounds_5_2 h_intro_var_4 h_third_point hAdd h_mem_3 h_intro_7 h_intro_var_20 hSub symplectic_faithful transfer_equiv h_bounded volume_zero h_bound_mono_exp
      hType)

theorem q_series_convergence_property_valuation_height_bounds_5_2 (h_intro_var_4 : formal_group_existence_uniqueness) (h_third_point : existence_of_third_point)
    (hAdd : formal_series_sum_negation) (hs_component : coefficient_agreement_iff) (h_mem_3 : transcendental_polar_existence)
    (h_intro_7 : polar_sum_zero) (h_intro_var_20 : degree_bound_sum_difference_valuation_height_bounds_5_2) (hSub : multiplicative_degree_identity)
    (symplectic_faithful : uniform_rational_bound) (transfer_equiv : trace_formula_mod_p) (h_bounded : main_theorem_implication_chain_valuation_height_bounds_5_4) (volume_zero : bad_reduction_case)
    (h_bound_25 : hasse_full_implication) (h_bound_mono_exp : coefficient_divisibility_implication) (hType : main_chain_of_implications_valuation_height_bounds_5) (h_q_series_height : existence_implication_chain)
    (delta_mul_integral : log_series_integrality) (h_approx_update : complex_analytic_exponential) (h_intro_var_2_2 : local_implies_global_coefficient)
    (integral_result : main_theorem_implication_chain_valuation_height_bounds_5_5) : q_series_convergence_property_valuation_height_bounds_5_4 :=
  integral_result
    (existence_of_formal_exponential_valuation_height_bounds_5_2 h_intro_var_4 h_third_point hAdd hs_component h_mem_3 h_intro_7 h_intro_var_20 hSub symplectic_faithful transfer_equiv h_bounded volume_zero h_bound_mono_exp
      hType h_q_series_height)
    delta_mul_integral h_approx_update hs_component h_intro_var_4
    (hasse_implies_divisor_bound_valuation_height_bounds_5_2 (hasse_bound_local_full h_intro_var_20 hSub symplectic_faithful transfer_equiv h_bounded volume_zero h_bound_25) h_intro_var_2_2)

end valuation_height_bounds_4
