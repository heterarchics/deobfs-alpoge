import Proofs.minkowski_extension_data

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

theorem main_theorem_under_sixteen_hypotheses (h1 : standard_extension_alias) (h2 : nonarchimedean_place_extension_prop) (h3 : place_lift_to_absolute_value_alias_prop) (h4 : extended_scheme_hyperelliptic_implication_prop) (h5 : infinite_place_degree_formula_prop) (reduction_coordinate_height_dichotomy : places_restriction_and_local_degree)
    (h7 : infinite_finite_implies_height_extension_main_approximation_theorem_2) (z_sub_x_ne_zero : place_formulas_implies_height_degree_main_approximation_theorem_3) (h_sub_ne_zero : height_degree_implies_extended_height) (eval_sum_result_2 : height_bound_implies_part_condition_main_approximation_theorem_2) (hd_one_one : alias_nonempty_special_object)
    (h12 : alias_support_finite_sum_bounded) (h13 : alias_integral_basis_bound) (one_minus_s_sq : approximation_from_main_hypotheses) (h_pow_le_3 : scheme_prop_f) (pow_k_eq_16 : alias_Flat) : main_hypotheses_bundle_main_approximation_theorem :=
  ⟨h1, h2, h3, h4, h7 h5 reduction_coordinate_height_dichotomy, z_sub_x_ne_zero h5 reduction_coordinate_height_dichotomy, h_sub_ne_zero (z_sub_x_ne_zero h5 reduction_coordinate_height_dichotomy), eval_sum_result_2 h4 (z_sub_x_ne_zero h5 reduction_coordinate_height_dichotomy), hd_one_one, h12,
    h_pow_le_3 h4 (z_sub_x_ne_zero h5 reduction_coordinate_height_dichotomy) hd_one_one (one_minus_s_sq h13), pow_k_eq_16⟩

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
