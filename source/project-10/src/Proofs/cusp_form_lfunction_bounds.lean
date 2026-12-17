module
public import Proofs.cusp_form_integral_decay
public import Proofs.modular_independence

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem cusp_form_integral_decay_valuation_height_bounds_5_2 (h_intro_var_39 : fourier_series_integral_formula_valuation_height_bounds_5_3) (hDiv : prime_power_epsilon_bounds)
    (h_intro_var_15 : main_theorem_path_a_valuation_height_bounds_5_2) : dirichlet_kernel_interpolation :=
  h_intro_var_15 h_intro_var_39 hDiv

theorem peterson_inner_product_coset_decomposition (h_intro_var_39 : fourier_series_integral_formula_valuation_height_bounds_5_3) (h_remaining_9 : sl2z_action_invariance_valuation_height_bounds_5_3) (h_intro_var_13 : main_theorem_path_b) :
    product_measure_concentration :=
  h_intro_var_13 h_intro_var_39 h_remaining_9

theorem truncated_integral_inequality_valuation_height_bounds_5_2 (h_remaining_9 : sl2z_action_invariance_valuation_height_bounds_5_3) (intro_g : lattice_point_existence_valuation_height_bounds_5) (h_intro_45 : invariance_implies_coset_bound)
    (h_aux_4 : lattice_bound_path) : truncated_integral_inequality_valuation_height_bounds_5_3 :=
  h_aux_4 intro_g (h_intro_45 h_remaining_9)

theorem norm_subconvexity_bound_from_ten_hypotheses (h_remaining_9 : sl2z_action_invariance_valuation_height_bounds_5_3) (h_intro_var_39 : fourier_series_integral_formula_valuation_height_bounds_5_3) (hDiv : prime_power_epsilon_bounds)
    (h_intro_var_15 : main_theorem_path_a_valuation_height_bounds_5_2) (h_intro_var_13 : main_theorem_path_b) (intro_g : lattice_point_existence_valuation_height_bounds_5) (h_intro_45 : invariance_implies_coset_bound)
    (h_aux_4 : lattice_bound_path) (h_main_path_c : main_theorem_path_c_2) : norm_subconvexity_bound_valuation_height_bounds_5_3 :=
  h_main_path_c (cusp_form_integral_decay_valuation_height_bounds_5_2 h_intro_var_39 hDiv h_intro_var_15) (peterson_inner_product_coset_decomposition h_intro_var_39 h_remaining_9 h_intro_var_13)
    (truncated_integral_inequality_valuation_height_bounds_5_2 h_remaining_9 intro_g h_intro_45 h_aux_4) hDiv

theorem period_lfunction_inequality_from_ten_hypotheses (cusp_form_analyticity_2 : cusp_form_analyticity) (h_remaining_9 : sl2z_action_invariance_valuation_height_bounds_5_3)
    (h_intro_var_39 : fourier_series_integral_formula_valuation_height_bounds_5_3) (h_intro_var_13 : main_theorem_path_b) (h_main_3 : hypothesis_a_implies_b_valuation_height_bounds_5) (poly_span_vanishing : hypothesis_a_implies_countable_closure)
    (h_change_vars : area_formula_fiber_cardinality_valuation_height_bounds_5_2) (lattice_sum_integral_bounds_2 : lattice_sum_integral_bounds) (main_chain_hypothesis : main_chain_to_valuation_height_bounds_5_2) :
    period_lfunction_inequality_valuation_height_bounds_5_3 :=
  main_chain_hypothesis cusp_form_analyticity_2 (h_main_3 cusp_form_analyticity_2) (poly_span_vanishing cusp_form_analyticity_2) h_change_vars lattice_sum_integral_bounds_2 (peterson_inner_product_coset_decomposition h_intro_var_39 h_remaining_9 h_intro_var_13)

theorem period_lfunction_equality_from_eleven_hypotheses (cusp_form_analyticity_2 : cusp_form_analyticity) (h_remaining_9 : sl2z_action_invariance_valuation_height_bounds_5_3)
    (h_intro_var_39 : fourier_series_integral_formula_valuation_height_bounds_5_3) (h_intro_var_13 : main_theorem_path_b) (h_main_3 : hypothesis_a_implies_b_valuation_height_bounds_5) (poly_span_vanishing : hypothesis_a_implies_countable_closure)
    (h_change_vars : area_formula_fiber_cardinality_valuation_height_bounds_5_2) (lattice_sum_integral_bounds_2 : lattice_sum_integral_bounds) (main_chain_hypothesis : main_chain_to_valuation_height_bounds_5_2)
    (h_gamma : main_chain_to_valuation_height_bounds_5_3) : period_lfunction_equality_valuation_height_bounds_5_3 :=
  h_gamma cusp_form_analyticity_2 h_change_vars lattice_sum_integral_bounds_2 (peterson_inner_product_coset_decomposition h_intro_var_39 h_remaining_9 h_intro_var_13)
    (period_lfunction_inequality_from_ten_hypotheses cusp_form_analyticity_2 h_remaining_9 h_intro_var_39 h_intro_var_13 h_main_3 poly_span_vanishing h_change_vars lattice_sum_integral_bounds_2 main_chain_hypothesis)

theorem conductor_divides_level_from_five_hypotheses (h_bound_25 : hasse_bound_local) (h_intro_2 : slash_two_invariance_under_beta_translates_valuation_height_bounds_5_3)
    (h_applied_lemma : slash_invariance_implies_coefficient_divisibility) (h_intro_21 : slash_invariance_implies_p2_divisibility) (term_fedysb : chain_to_valuation_height_bounds_5_2) :
    conductor_divides_level_valuation_height_bounds_5_3 :=
  term_fedysb h_bound_25 (h_applied_lemma h_intro_2) (h_intro_21 h_intro_2 (h_applied_lemma h_intro_2))

theorem cusp_form_multiplier_property_from_four_hypotheses (cusp_form_analyticity_2 : cusp_form_analyticity) (h_lattice_equiv : gamma0_conjugation_mod_pk) (h_bound_25 : hasse_bound_local)
    (valuation_height_bound_2 : chain_to_valuation_height_bounds_5_3) : cusp_form_multiplier_property_valuation_height_bounds_5_3 :=
  valuation_height_bound_2 cusp_form_analyticity_2 h_lattice_equiv h_bound_25

theorem injective_fiber_bound_from_six_hypotheses (analytic_coeff_bounds : analytic_coefficient_inequality) (h_coeff_comparison : power_series_integer_combination)
    (h_intro_16 : eta_series_power_series) (divisor_bound_2 : meromorphic_factorization) (inter_independence_cond : sl2z_action_upper_half_plane)
    (modular_power_series_2 : modular_power_series_analysis) : injective_fiber_bound_valuation_height_bounds_5_3 :=
  modular_power_series_2 analytic_coeff_bounds h_coeff_comparison h_intro_16 divisor_bound_2 inter_independence_cond

theorem separating_fiber_bound_from_injective_bound (modular_power_series_2 : injective_fiber_bound_valuation_height_bounds_5_3) (upper_half_plane_fundamental : upper_half_plane_fundamental_lemmas) :
    separating_fiber_bound_valuation_height_bounds_5_3 :=
  upper_half_plane_fundamental modular_power_series_2

theorem eisenstein_separating_property_from_three_hypotheses (computable_expression : eisenstein_q_expansion) (trace_congruence : eisenstein_series_bounds)
    (h_transfer_2 : q_series_analytic_properties) : eisenstein_separating_property_valuation_height_bounds_5_3 :=
  h_transfer_2 computable_expression trace_congruence

theorem ten_hypotheses_imply_bounded_distinct_orbit_points (modular_power_series_2 : injective_fiber_bound_valuation_height_bounds_5_3) (upper_half_plane_fundamental : upper_half_plane_fundamental_lemmas)
    (computable_expression : eisenstein_q_expansion) (trace_congruence : eisenstein_series_bounds) (h_transfer_2 : q_series_analytic_properties)
    (valuation_bounds_3 : sl2z_coprime_bounds) (h_diophantine_approx : weierstrass_sigma_properties) (h_q_series_height : q_series_convergence_property_valuation_height_bounds_5_4) (cusp_form_analyticity_2 : cusp_form_analyticity)
    (cusp_countability_hyp : modular_group_cusp_countability) : bounded_distinct_orbit_points_exist_valuation_height_bounds_5_3 :=
  cusp_countability_hyp (separating_fiber_bound_from_injective_bound modular_power_series_2 upper_half_plane_fundamental) (eisenstein_separating_property_from_three_hypotheses computable_expression trace_congruence h_transfer_2)
    valuation_bounds_3 h_diophantine_approx h_q_series_height cusp_form_analyticity_2

theorem four_hypotheses_imply_logarithmic_coefficient_bound (cusp_countability_hyp : bounded_distinct_orbit_points_exist_valuation_height_bounds_5_3) (valuation_height_bound_2 : cusp_form_multiplier_property_valuation_height_bounds_5_3)
    (cusp_form_analyticity_2 : cusp_form_analyticity) (h_coeff_bound_6 : additive_hom_lattice) : logarithmic_coefficient_bound_valuation_height_bounds_5_3 :=
  h_coeff_bound_6 cusp_countability_hyp valuation_height_bound_2 cusp_form_analyticity_2

theorem nine_hypotheses_imply_subconvexity_bound (delta_mul_integral : lfunction_is_hasse) (h_intro_var_2_2 : local_root_bounds_and_continuity)
    (term_fedysb : conductor_divides_level_valuation_height_bounds_5_3) (h_coeff_bound_6 : logarithmic_coefficient_bound_valuation_height_bounds_5_3) (main_chain_hypothesis : period_lfunction_inequality_valuation_height_bounds_5_3)
    (h_main_path_c : norm_subconvexity_bound_valuation_height_bounds_5_3) (h_change_vars : lattice_min_bound_by_height_valuation_height_bounds_5_2) (h_genus_bound : curve_height_bound_by_radical)
    (h_curve_height_bounds : chain_implies_subconvexity) : subconvexity_bound :=
  h_curve_height_bounds delta_mul_integral h_intro_var_2_2 term_fedysb h_coeff_bound_6 main_chain_hypothesis h_main_path_c h_change_vars h_genus_bound

theorem nine_hypotheses_imply_opaque_conclusion_variant (delta_mul_integral : lfunction_is_hasse) (h_intro_var_2_2 : local_root_bounds_and_continuity)
    (term_fedysb : conductor_divides_level_valuation_height_bounds_5_3) (h_coeff_bound_6 : logarithmic_coefficient_bound_valuation_height_bounds_5_3) (main_chain_hypothesis : period_lfunction_inequality_valuation_height_bounds_5_3)
    (h_main_path_c : norm_subconvexity_bound_valuation_height_bounds_5_3) (h_change_vars : lattice_min_bound_by_height_valuation_height_bounds_5_2) (h_genus_bound : abc_conjecture_implies_curve_height_bound)
    (h_curve_height_bounds : chain_implies_subconvexity) : main_implies_subconvexity_valuation_height_bounds_5_3 :=
  fun habc ↦
    nine_hypotheses_imply_subconvexity_bound delta_mul_integral h_intro_var_2_2 term_fedysb h_coeff_bound_6 main_chain_hypothesis h_main_path_c h_change_vars (h_genus_bound habc) h_curve_height_bounds

end valuation_height_bounds_4
