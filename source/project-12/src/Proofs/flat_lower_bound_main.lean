import Proofs.diophantine_valuation_bounds

namespace bounded_height_framework.valuation_family_main_theorem
open bounded_height_framework.valuation_derivation_framework

def main_implication_prop : Prop := Choice → choice_nonneg_valuation → choice_nonneg_extended → valuation_comparison_property → top_predicate_with_square_condition → triple_nat → complex_witness_predicate → outer_case_with_solution_equality → decomposition_data_submodule_elimination_and_entropy_2

theorem main_theorem_11 (r : uniform_shift_bound_section_bundle_quotient) (c : opaque_prop_implies_choice) (t : implies_valuation_invariance_under_perm) (h1 : valuation_family_structure choice_max_order_preservation) (h2 : valuation_family_structure choice_dominance) (h3 : choice_nonneg_valuation)
    (h4 : choice_nonneg_extended) (h5 : valuation_comparison_property) (reduction_coordinate_height_dichotomy : valuation_family_structure choice_top_preservation) (h7 : valuation_family_structure choice_flat_propagation) (z_sub_x_ne_zero : valuation_family_structure choice_flat_negation) (h_sub_ne_zero : valuation_family_structure choice_flat_bound)
    (eval_sum_result : valuation_family_structure triple_nat) (h_pow_le_3 : complex_witness_predicate) (hd_one_one : valuation_family_structure outer_case_with_solution_equality) (one_minus_s_sq : valuation_family_structure valuation_data_diophantine_approximation_framework_2) (g1 : top_predicate_derivation) (g2 : conclusion_from_choice_and_conditions)
    (unit_valuation_of_u3 : main_implication_prop) (analytic_zeta_polynomial_dependence_result : wronskian_linear_combination) (auxiliary_lie_divisor_coefficient_bound : implication_to_padic_alg_cl) : modular_action_structure :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  auxiliary_lie_divisor_coefficient_bound analytic_zeta_polynomial_dependence_result (g2 c t h3 h4 h5 e (reduction_coordinate_height_dichotomy r c t) (h7 r c t) (z_sub_x_ne_zero r c t) (h_sub_ne_zero r c t))
    (unit_valuation_of_u3 c h3 h4 h5 e (eval_sum_result r c t) h_pow_le_3 (hd_one_one r c t)) (one_minus_s_sq r c t)

end bounded_height_framework.valuation_family_main_theorem
