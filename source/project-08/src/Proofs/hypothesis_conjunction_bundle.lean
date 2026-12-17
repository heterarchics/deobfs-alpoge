module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4

theorem conjunction_of_many_hypotheses (computable_bound : modular_character_sum) (log_bounded : rep_mod_p_satisfies_condition) (hMod : theta_series_modular_transformation_valuation_height_bounds_5)
    (h_transfer_4 : modular_form_discriminant_basis_valuation_height_bounds_5) (intro_param : modular_form_q_expansion) (twisted_period_equiv : galois_equiv_modular_forms) (h_fintype_instance : eisstein_series_galois_action)
    (h_height_bound_10 : elliptic_curve_height_bound_valuation_height_bounds_5_4) (prop_j : modular_form_sl2z_action) (h_impl : additive_character_sums_zmod)
    (h_join_defect : character_sum_implication) (h_param_19 : valuation_nonvanishing_implication) (h_intro_param_7 : det_two_by_two_zmod) (mid_bound : quadratic_form_counting_bound_valuation_height_bounds_5_2)
    (spectral_norm_ineq : spectral_norm_inequality) (h_theta_bilinear_bound : theta_sum_and_bilinear_bound) (h_energy_estimates : theta_energy_estimates)
    (h_param_4 : main_theorem_hypotheses_eleven) (h_hypothesis_3 : hypothesis_chain_for_height_bound) (h_valuation_height_bound : implication_to_conclusion_valuation_height_bounds_5)
    (h_multi_conclusion : height_security_bounds) (h_intro_46 : local_height_addition_formula) (h_integrality_bounds : global_torsion_height_bound_valuation_height_bounds_5_3) (h_phi_2 : p_torsion_product_number_field_valuation_height_bounds_5_3)
    (h_weierstrass_surjective : weierstrass_parametrization_surjective) (h_7 : variable_change_x_scaling) :
    height_bound_disjunction ∧ height_bound_with_discriminant_valuation_height_bounds_5 ∧ explicit_prime_bound_expanded := by
  have integral_result := intro_param h_transfer_4
  have h_mod_result := prop_j twisted_period_equiv h_fintype_instance hMod h_weierstrass_surjective h_phi_2
  have evaluate_at_onepoint := h_param_19 (h_join_defect h_impl) hMod integral_result
  have h_growth_lower_bound_2 := h_intro_param_7 h_intro_46 h_7 h_phi_2 h_mod_result computable_bound log_bounded h_height_bound_10
  have hc_quotient := h_energy_estimates mid_bound spectral_norm_ineq h_theta_bilinear_bound
  have evaluate_result := h_param_4 computable_bound log_bounded hMod integral_result twisted_period_equiv h_height_bound_10 h_mod_result evaluate_at_onepoint h_growth_lower_bound_2 hc_quotient
  have h_bound_41 := h_valuation_height_bound evaluate_result (h_hypothesis_3 h_integrality_bounds h_phi_2 h_7 h_mod_result computable_bound log_bounded h_height_bound_10)
  exact ⟨h_bound_41, h_multi_conclusion h_bound_41⟩

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
