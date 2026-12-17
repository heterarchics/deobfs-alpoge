module
public import Proofs.derivative_height_conjectures

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem result_from_five_hypotheses (h_intro_var_20 : fourier_series_integral_formula_valuation_height_bounds_5_3) (h_intro_var_13 : product_measure_concentration) (h_remaining_9 : sl2z_action_invariance_valuation_height_bounds_5_3)
    (h_main_path_c : norm_subconvexity_bound_valuation_height_bounds_5_3) (h_intro_23 : decay_implies_consequence_valuation_height_bounds_5_3) : cusp_form_decay_bound_valuation_height_bounds_5_3 :=
  h_intro_23 h_intro_var_20 h_intro_var_13 h_remaining_9 h_main_path_c

theorem result_from_eight_hypotheses (mellin_identity : mellin_lfunction_identity) (h_intro_var_20 : fourier_series_integral_formula_valuation_height_bounds_5_3)
    (h_intro_var_13 : product_measure_concentration) (h_remaining_9 : sl2z_action_invariance_valuation_height_bounds_5_3) (h_main_path_c : norm_subconvexity_bound_valuation_height_bounds_5_3) (h_intro_23 : decay_implies_consequence_valuation_height_bounds_5_3)
    (hInv : gamma_inverse_growth_bound) (h_adjoin_norm_bound : local_bound_bundle_valuation_height_bounds_5_3) : Lfunction_polynomial_growth_bound :=
  h_adjoin_norm_bound mellin_identity (result_from_five_hypotheses h_intro_var_20 h_intro_var_13 h_remaining_9 h_main_path_c h_intro_23) hInv

theorem result_from_three_hypotheses (mellin_identity : mellin_lfunction_identity) (hDiv : prime_power_epsilon_bounds)
    (h_reverse : local_bound_consequence) : local_bound_M_power :=
  h_reverse mellin_identity hDiv

theorem result_from_twelve_hypotheses (mellin_identity : mellin_lfunction_identity) (h_intro_var_20 : fourier_series_integral_formula_valuation_height_bounds_5_3) (h_intro_var_13 : product_measure_concentration)
    (h_remaining_9 : sl2z_action_invariance_valuation_height_bounds_5_3) (h_main_path_c : norm_subconvexity_bound_valuation_height_bounds_5_3) (h_intro_23 : decay_implies_consequence_valuation_height_bounds_5_3) (hInv : gamma_inverse_growth_bound)
    (h_adjoin_norm_bound : local_bound_bundle_valuation_height_bounds_5_3) (nonvanishing_bound : local_nonvanishing_bound_valuation_height_bounds_5) (hDiv : prime_power_epsilon_bounds)
    (h_reverse : local_bound_consequence) (h_extra_hypothesis : main_modular_form_implication_valuation_height_bounds_5_3) : derivative_bound_normalized :=
  h_extra_hypothesis (result_from_eight_hypotheses mellin_identity h_intro_var_20 h_intro_var_13 h_remaining_9 h_main_path_c h_intro_23 hInv h_adjoin_norm_bound) nonvanishing_bound
    (result_from_three_hypotheses mellin_identity hDiv h_reverse)

theorem result_from_three_hypotheses_variant (mellin_identity : mellin_lfunction_identity) (cusp_form_analyticity_2 : cusp_form_analyticity)
    (h_applied_result : combined_modular_implication) : cusp_form_evaluation_bound :=
  h_applied_result mellin_identity cusp_form_analyticity_2

theorem rational_point_bound_from_three_hypotheses (hMin : bounded_sixth_power_divisor) (h_intro_51 : canonical_height_convergence) (h_transfer_property : rational_point_implication) :
    weierstrass_curve_rational_point_bound :=
  h_transfer_property hMin h_intro_51

theorem height_lower_bound_from_seven_hypotheses (hMin : bounded_sixth_power_divisor) (h_intro_51 : canonical_height_convergence)
    (h_transfer_property : rational_point_implication) (h_parallelogram_law : height_parallelogram_law) (h_intro_var_30 : canonical_height_lower_bound_log_max_valuation_height_bounds_5_3)
    (h_param_12 : reduction_positive_definite_matrix) (field_ext_intro : lattice_to_modular_implication) : height_lower_bound_valuation_height_bounds_5_3 :=
  field_ext_intro (rational_point_bound_from_three_hypotheses hMin h_intro_51 h_transfer_property) h_parallelogram_law h_intro_var_30 h_param_12

theorem denominator_bound_from_twenty_two_hypotheses (delta_mul_integral : lfunction_is_hasse) (h_intro_var_2_2 : local_root_bounds_and_continuity)
    (h_bound_25 : hasse_bound_local) (term_fedysb : conductor_divides_level_valuation_height_bounds_5_3) (h_coeff_bound_6 : logarithmic_coefficient_bound_valuation_height_bounds_5_3) (mellin_identity : mellin_lfunction_identity)
    (cusp_form_analyticity_2 : cusp_form_analyticity) (h_combined_modular : combined_modular_implication) (h_applied_lemma : bounded_prime_not_dividing_valuation_height_bounds_5_3)
    (h_intro_var_20 : fourier_series_integral_formula_valuation_height_bounds_5_3) (h_intro_var_13 : product_measure_concentration) (h_remaining_9 : sl2z_action_invariance_valuation_height_bounds_5_3) (h_main_path_c : norm_subconvexity_bound_valuation_height_bounds_5_3)
    (h_intro_23 : decay_implies_consequence_valuation_height_bounds_5_3) (hInv : gamma_inverse_growth_bound) (h_adjoin_norm_bound : local_bound_bundle_valuation_height_bounds_5_3)
    (nonvanishing_bound : local_nonvanishing_bound_valuation_height_bounds_5) (hDiv : prime_power_epsilon_bounds) (h_reverse : local_bound_consequence)
    (h_extra_hypothesis : main_modular_form_implication_valuation_height_bounds_5_3) (discriminant_bound_4 : szpiro_discriminant_bound) (h_root_intro : main_theorem_implication_chain_valuation_height_bounds_5_7) :
    denominator_bound_valuation_height_bounds_5 :=
  h_root_intro delta_mul_integral h_intro_var_2_2 h_bound_25 term_fedysb h_coeff_bound_6 (result_from_three_hypotheses_variant mellin_identity cusp_form_analyticity_2 h_combined_modular) h_applied_lemma
    (result_from_twelve_hypotheses mellin_identity h_intro_var_20 h_intro_var_13 h_remaining_9 h_main_path_c h_intro_23 hInv h_adjoin_norm_bound nonvanishing_bound hDiv h_reverse h_extra_hypothesis) discriminant_bound_4

theorem iterated_deriv_regulator_bound_from_twenty_five_hypotheses (delta_mul_integral : lfunction_is_hasse) (h_intro_var_2_2 : local_root_bounds_and_continuity)
    (term_fedysb : conductor_divides_level_valuation_height_bounds_5_3) (mellin_identity : mellin_lfunction_identity) (h_intro_var_20 : fourier_series_integral_formula_valuation_height_bounds_5_3) (h_intro_var_13 : product_measure_concentration)
    (h_remaining_9 : sl2z_action_invariance_valuation_height_bounds_5_3) (h_main_path_c : norm_subconvexity_bound_valuation_height_bounds_5_3) (h_intro_23 : decay_implies_consequence_valuation_height_bounds_5_3) (hInv : gamma_inverse_growth_bound)
    (h_adjoin_norm_bound : local_bound_bundle_valuation_height_bounds_5_3) (nonvanishing_bound : local_nonvanishing_bound_valuation_height_bounds_5) (hDiv : prime_power_epsilon_bounds)
    (h_reverse : local_bound_consequence) (h_extra_hypothesis : main_modular_form_implication_valuation_height_bounds_5_3) (discriminant_bound_4 : szpiro_discriminant_bound)
    (hMin : bounded_sixth_power_divisor) (h_intro_51 : canonical_height_convergence) (h_transfer_property : rational_point_implication)
    (intro_hyp_2 : uniform_bounded_torsion_finset_valuation_height_bounds_5_3) (h_parallelogram_law : height_parallelogram_law) (h_intro_var_30 : canonical_height_lower_bound_log_max_valuation_height_bounds_5_3)
    (h_param_12 : reduction_positive_definite_matrix) (field_ext_intro : lattice_to_modular_implication) (h_mod_condition : main_conclusion_implication_valuation_height_bounds_5) : iterated_deriv_regulator_bound :=
  h_mod_condition delta_mul_integral h_intro_var_2_2 term_fedysb
    (result_from_twelve_hypotheses mellin_identity h_intro_var_20 h_intro_var_13 h_remaining_9 h_main_path_c h_intro_23 hInv h_adjoin_norm_bound nonvanishing_bound hDiv h_reverse h_extra_hypothesis) discriminant_bound_4
    (rational_point_bound_from_three_hypotheses hMin h_intro_51 h_transfer_property) intro_hyp_2
    (height_lower_bound_from_seven_hypotheses hMin h_intro_51 h_transfer_property h_parallelogram_law h_intro_var_30 h_param_12 field_ext_intro)

theorem small_point_existence_from_twenty_seven_hypotheses (delta_mul_integral : lfunction_is_hasse) (h_intro_var_2_2 : local_root_bounds_and_continuity)
    (term_fedysb : conductor_divides_level_valuation_height_bounds_5_3) (mellin_identity : mellin_lfunction_identity) (h_intro_var_20 : fourier_series_integral_formula_valuation_height_bounds_5_3) (h_intro_var_13 : product_measure_concentration)
    (h_remaining_9 : sl2z_action_invariance_valuation_height_bounds_5_3) (h_main_path_c : norm_subconvexity_bound_valuation_height_bounds_5_3) (h_intro_23 : decay_implies_consequence_valuation_height_bounds_5_3) (hInv : gamma_inverse_growth_bound)
    (h_adjoin_norm_bound : local_bound_bundle_valuation_height_bounds_5_3) (nonvanishing_bound : local_nonvanishing_bound_valuation_height_bounds_5) (hDiv : prime_power_epsilon_bounds)
    (h_reverse : local_bound_consequence) (h_extra_hypothesis : main_modular_form_implication_valuation_height_bounds_5_3) (discriminant_bound_4 : szpiro_discriminant_bound)
    (hMin : bounded_sixth_power_divisor) (h_intro_51 : canonical_height_convergence) (h_transfer_property : rational_point_implication)
    (intro_hyp_2 : uniform_bounded_torsion_finset_valuation_height_bounds_5_3) (h_parallelogram_law : height_parallelogram_law) (h_intro_var_30 : canonical_height_lower_bound_log_max_valuation_height_bounds_5_3)
    (h_param_12 : reduction_positive_definite_matrix) (field_ext_intro : lattice_to_modular_implication) (h_mod_condition : main_conclusion_implication_valuation_height_bounds_5)
    (h_intro_var_5 : height_lower_bound_c4_c6) (symplectic_faithful : final_implication_chain_valuation_height_bounds_5) : small_point_existence :=
  symplectic_faithful
    (iterated_deriv_regulator_bound_from_twenty_five_hypotheses delta_mul_integral h_intro_var_2_2 term_fedysb mellin_identity h_intro_var_20 h_intro_var_13 h_remaining_9 h_main_path_c h_intro_23 hInv h_adjoin_norm_bound nonvanishing_bound hDiv
      h_reverse h_extra_hypothesis discriminant_bound_4 hMin h_intro_51 h_transfer_property intro_hyp_2 h_parallelogram_law h_intro_var_30 h_param_12 field_ext_intro h_mod_condition)
    h_intro_var_5 (rational_point_bound_from_three_hypotheses hMin h_intro_51 h_transfer_property) h_parallelogram_law h_intro_var_30 h_param_12

theorem main_consequence_bundle_from_thirty_hypotheses (delta_mul_integral : lfunction_is_hasse) (h_intro_var_2_2 : local_root_bounds_and_continuity)
    (h_bound_25 : hasse_bound_local) (term_fedysb : conductor_divides_level_valuation_height_bounds_5_3) (h_coeff_bound_6 : logarithmic_coefficient_bound_valuation_height_bounds_5_3) (mellin_identity : mellin_lfunction_identity)
    (cusp_form_analyticity_2 : cusp_form_analyticity) (h_combined_modular : combined_modular_implication) (h_applied_lemma : bounded_prime_not_dividing_valuation_height_bounds_5_3)
    (h_intro_var_20 : fourier_series_integral_formula_valuation_height_bounds_5_3) (h_intro_var_13 : product_measure_concentration) (h_remaining_9 : sl2z_action_invariance_valuation_height_bounds_5_3) (h_main_path_c : norm_subconvexity_bound_valuation_height_bounds_5_3)
    (h_intro_23 : decay_implies_consequence_valuation_height_bounds_5_3) (hInv : gamma_inverse_growth_bound) (h_adjoin_norm_bound : local_bound_bundle_valuation_height_bounds_5_3)
    (nonvanishing_bound : local_nonvanishing_bound_valuation_height_bounds_5) (hDiv : prime_power_epsilon_bounds) (h_reverse : local_bound_consequence)
    (h_extra_hypothesis : main_modular_form_implication_valuation_height_bounds_5_3) (h_root_intro : main_theorem_implication_chain_valuation_height_bounds_5_7) (hMin : bounded_sixth_power_divisor)
    (h_intro_51 : canonical_height_convergence) (h_transfer_property : rational_point_implication) (h_parallelogram_law : height_parallelogram_law) (h_param_12 : reduction_positive_definite_matrix)
    (field_ext_intro : lattice_to_modular_implication) (h_mod_condition : main_conclusion_implication_valuation_height_bounds_5) (h_intro_var_5 : height_lower_bound_c4_c6)
    (symplectic_faithful : final_implication_chain_valuation_height_bounds_5) (discriminant_bound_4 : abc_conjecture → szpiro_discriminant_bound) (h_intro_var_30 : abc_conjecture → canonical_height_lower_bound_log_max_valuation_height_bounds_5_3)
    (intro_hyp_2 : abc_conjecture → uniform_bounded_torsion_finset_valuation_height_bounds_5_3) : main_consequence_bundle := fun habc ↦
  ⟨iterated_deriv_regulator_bound_from_twenty_five_hypotheses delta_mul_integral h_intro_var_2_2 term_fedysb mellin_identity h_intro_var_20 h_intro_var_13 h_remaining_9 h_main_path_c h_intro_23 hInv h_adjoin_norm_bound nonvanishing_bound hDiv
      h_reverse h_extra_hypothesis (discriminant_bound_4 habc) hMin h_intro_51 h_transfer_property (intro_hyp_2 habc) h_parallelogram_law (h_intro_var_30 habc) h_param_12 field_ext_intro h_mod_condition,
    denominator_bound_from_twenty_two_hypotheses delta_mul_integral h_intro_var_2_2 h_bound_25 term_fedysb h_coeff_bound_6 mellin_identity cusp_form_analyticity_2 h_combined_modular h_applied_lemma h_intro_var_20 h_intro_var_13
      h_remaining_9 h_main_path_c h_intro_23 hInv h_adjoin_norm_bound nonvanishing_bound hDiv h_reverse h_extra_hypothesis (discriminant_bound_4 habc) h_root_intro,
    small_point_existence_from_twenty_seven_hypotheses delta_mul_integral h_intro_var_2_2 term_fedysb mellin_identity h_intro_var_20 h_intro_var_13 h_remaining_9 h_main_path_c h_intro_23 hInv h_adjoin_norm_bound nonvanishing_bound
      hDiv h_reverse h_extra_hypothesis (discriminant_bound_4 habc) hMin h_intro_51 h_transfer_property (intro_hyp_2 habc) h_parallelogram_law (h_intro_var_30 habc) h_param_12 field_ext_intro h_mod_condition
      h_intro_var_5 symplectic_faithful,
    height_lower_bound_from_seven_hypotheses hMin h_intro_51 h_transfer_property h_parallelogram_law (h_intro_var_30 habc) h_param_12 field_ext_intro⟩

theorem derivative_bound_conjecture_from_eighteen_hypotheses (delta_mul_integral : lfunction_is_hasse) (h_intro_var_2_2 : local_root_bounds_and_continuity)
    (mellin_identity : mellin_lfunction_identity) (h_intro_var_20 : fourier_series_integral_formula_valuation_height_bounds_5_3) (h_intro_var_13 : product_measure_concentration) (h_remaining_9 : sl2z_action_invariance_valuation_height_bounds_5_3)
    (h_main_path_c : norm_subconvexity_bound_valuation_height_bounds_5_3) (h_intro_23 : decay_implies_consequence_valuation_height_bounds_5_3) (hInv : gamma_inverse_growth_bound)
    (h_adjoin_norm_bound : local_bound_bundle_valuation_height_bounds_5_3) (nonvanishing_bound : local_nonvanishing_bound_valuation_height_bounds_5) (hDiv : prime_power_epsilon_bounds)
    (h_reverse : local_bound_consequence) (h_extra_hypothesis : main_modular_form_implication_valuation_height_bounds_5_3) (h_intro_var_5 : height_lower_bound_c4_c6)
    (h_lattice_norm_bound : lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2) (h_size_param : main_theorem_implication_chain_valuation_height_bounds_5_6) : derivative_bound_conjecture_valuation_height_bounds_5_3 :=
  h_size_param delta_mul_integral h_intro_var_2_2
    (result_from_twelve_hypotheses mellin_identity h_intro_var_20 h_intro_var_13 h_remaining_9 h_main_path_c h_intro_23 hInv h_adjoin_norm_bound nonvanishing_bound hDiv h_reverse h_extra_hypothesis) h_intro_var_5
    h_lattice_norm_bound

theorem height_reduction_conjecture_from_main_result (hMin : bounded_sixth_power_divisor) (h_intro_51 : canonical_height_convergence)
    (h_transfer_property : rational_point_implication) (h_parallelogram_law : height_parallelogram_law) (h_intro_var_30 : canonical_height_lower_bound_log_max_valuation_height_bounds_5_3)
    (h_param_12 : reduction_positive_definite_matrix) (symplectic_faithful : height_reduction_implication_chain) : height_reduction_conjecture :=
  symplectic_faithful (rational_point_bound_from_three_hypotheses hMin h_intro_51 h_transfer_property) h_parallelogram_law h_intro_var_30 h_param_12

end valuation_height_bounds_4
