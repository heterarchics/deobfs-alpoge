module
public import Proofs.sieve_weight_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

theorem abc_inequality_implies_K_at_least_one {ε : ℝ} {K : ℕ} (h : abc_inequality ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have h2 := h 1 1 2 one_pos one_pos (Nat.coprime_one_left 1) rfl
    rw [hK] at h2
    norm_num at h2
  · exact_mod_cast hK

theorem abc_inequality_implies_hall_conjecture_at_fifty (hInt : abc_inequality_implies_abc_variant) (h_bound_10 : abc_implies_hall_with_radical) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) : hall_conjecture_with_radical_inequality (1 / 50) (K 49) := by
  have h_sq_le_2 : abc_inequality (1 / 50) (K 49) := by
    have := hK 49
    norm_num at this ⊢
    exact this
  exact h_bound_10 _ _ (by norm_num) (by norm_num) (abc_inequality_implies_K_at_least_one h_sq_le_2) (hInt _ _ h_sq_le_2)

theorem cusp_form_norm_bound_from_divisor_and_sieve (hDiv : main_conjecture_statement_valuation_height_bounds_5) (h_intro_var_15 : conjecture_implies_sieve_bound_valuation_height_bounds_5_3)
    (h_main_path_c : sieve_bound_implies_main_result) (h_intro_var_39 : fourier_series_integral_formula_valuation_height_bounds_5_3) (h_intro_var_13 : product_measure_concentration)
    (h_aux_4 : truncated_integral_inequality_valuation_height_bounds_5_3) : cusp_form_norm_bound_property composite_bound_function_valuation_height_bounds_5 :=
  h_main_path_c _ _ (h_intro_var_15 _ h_intro_var_39 hDiv) h_intro_var_13 h_aux_4 hDiv

theorem lattice_existence_from_analytic_and_arithmetic_chain (hLP : alternative_conjecture_statement_valuation_height_bounds_5) (h_root_intro : analytic_bound_for_m)
    (h_intro_var_23 : conjecture_implies_analytic_result_valuation_height_bounds_5_2) (h_intro_16 : analytic_to_arithmetic_transfer_valuation_height_bounds_5_3) (hSt : arithmetic_to_orbit_bound)
    (h_analytic_at_6 : orbit_bound_to_lattice_existence) (h_s_upper_bound : analytic_coefficient_inequality) (h_intro_var_11 : power_series_integer_combination) (h_intro_5 : meromorphic_factorization)
    (local_hyp : sl2z_action_upper_half_plane) (h_transfer_2 : eisenstein_separating_property_valuation_height_bounds_5_3) (valuation_bounds_3 : sl2z_coprime_bounds)
    (h_diophantine_approx : weierstrass_sigma_properties) (h_q_series_height : q_series_convergence_property_valuation_height_bounds_5_4) (hE : cusp_form_analyticity) (valuation_height_bound_2 : cusp_form_multiplier_property_valuation_height_bounds_5_3) :
    existence_small_period_lattice_point scaled_log_bound_valuation_height_bounds_5 :=
  h_analytic_at_6 _ (hSt _ (h_intro_16 _ (h_intro_var_23 constant_x (by unfold constant_x; norm_num) h_s_upper_bound h_intro_var_11 hLP h_intro_5 local_hyp
    h_root_intro)) h_transfer_2 valuation_bounds_3 h_diophantine_approx h_q_series_height hE) valuation_height_bound_2 hE

theorem lfunction_denominator_bound_from_lattice_and_cusp (h_last_hyp_3 : lattice_existence_to_lfunction_bound_valuation_height_bounds_5_3) (h_coeff_bound_6 : existence_small_period_lattice_point scaled_log_bound_valuation_height_bounds_5)
    (h_main_path_c : cusp_form_norm_bound_property composite_bound_function_valuation_height_bounds_5) (delta_mul_integral : lfunction_is_hasse)
    (hCoeff : local_root_bounds_and_continuity) (algebraic_input : period_lfunction_inequality_valuation_height_bounds_5_3) (h_change_vars : lattice_min_bound_by_height_valuation_height_bounds_5_2) :
    l_function_denominator_bound_with_conductor composite_cusp_bound :=
  h_last_hyp_3 _ _ delta_mul_integral hCoeff h_coeff_bound_6 algebraic_input h_main_path_c h_change_vars

theorem main_result_a_conjecture_K_bound (h_curve_height_bounds : conjecture_explicit_bound)
    (h_coeff_bound_6 : existence_small_period_lattice_point scaled_log_bound_valuation_height_bounds_5) (h_main_path_c : cusp_form_norm_bound_property composite_bound_function_valuation_height_bounds_5)
    (h_intro_42 : ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) →
      weierstrass_max_coefficient_bound_valuation_height_bounds_5 (explicit_septic_bound_K K))
    (delta_mul_integral : lfunction_is_hasse) (hCoeff : local_root_bounds_and_continuity) (h_intro_6 : conductor_divides_level_valuation_height_bounds_5_3)
    (algebraic_input : period_lfunction_inequality_valuation_height_bounds_5_3) (h_change_vars : lattice_min_bound_by_height_valuation_height_bounds_5_2) : conjecture_K_bound := fun K hK =>
  h_curve_height_bounds _ _ _ delta_mul_integral hCoeff h_intro_6 h_coeff_bound_6 algebraic_input h_main_path_c h_change_vars (h_intro_42 K hK)

theorem derivative_lfunction_bound_from_grh_and_cusp (h_grh_height : grand_rh_re_formulation_valuation_height_bounds_5_3) (h_intro_23 : cusp_bound_from_prime_bound)
    (h_main_6 : lfunction_growth_from_cusp_bound_valuation_height_bounds_5_3) (three_div_sqrt_t : nonvanishing_with_explicit_bound) (h_reverse : near_one_bound_from_grh)
    (hCB : derivative_bound_from_growth_nonvanishing) (hDiv : main_conjecture_statement_valuation_height_bounds_5) (h_main_path_c : cusp_form_norm_bound_property composite_bound_function_valuation_height_bounds_5)
    (h_div_3 : mellin_lfunction_identity) (h_intro_var_39 : fourier_series_integral_formula_valuation_height_bounds_5_3) (h_intro_var_13 : product_measure_concentration) (h_module : sl2z_action_invariance_valuation_height_bounds_5_3) :
    derivative_lfunction_bound specialized_bound_function :=
  hCB _ _ _ (h_main_6 _ _ h_div_3 (h_intro_23 _ h_intro_var_39 h_intro_var_13 h_module h_main_path_c) h_grh_height) three_div_sqrt_t
    (h_reverse _ h_div_3 hDiv h_grh_height)

theorem derivative_lfunction_weierstrass_bound_valuation_height_bounds_5_3 (hCS : weierstrass_derivative_bound) (hCB : derivative_lfunction_bound specialized_bound_function)
    (delta_mul_integral : lfunction_is_hasse) (hCoeff : local_root_bounds_and_continuity) (h_intro_var_5 : height_lower_bound_c4_c6)
    (h_transfer_property : lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2) : derivative_lfunction_weierstrass_bound_valuation_height_bounds_5_2 triple_bound_valuation_height_bounds_5 :=
  hCS _ delta_mul_integral hCoeff hCB h_intro_var_5 h_transfer_property

theorem main_result_d_full_consequence (hSM : conditional_main_result_valuation_height_bounds_5) (hr_applied : level_dependent_point_reduction)
    (analytic_bound : derivative_bound_from_components) (hNB : denominator_bound_from_components_valuation_height_bounds_5_2) (h_extra_4 : point_reduction_from_derivative_bound)
    (h_2 : prime_bound_explicit) (hCB : derivative_lfunction_bound specialized_bound_function)
    (h_coeff_bound_6 : existence_small_period_lattice_point scaled_log_bound_valuation_height_bounds_5)
    (h_applied_result : ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) → weierstrass_period_lower_bound_valuation_height_bounds_5 (quadratic_bound_K K))
    (h_intro_var_30 : ∀ K : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → canonical_height_lower_bound_valuation_height_bounds_5_2 (inverse_combined_bound K))
    (intro_hyp_2 : ∀ K : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → torsion_subgroup_bounded (quadratic_bound_valuation_height_bounds_5 K))
    (hInt : abc_inequality_implies_abc_variant) (h_bound_10 : abc_implies_hall_with_radical) (h_left_kernel_4 : bounded_sixth_power_divisor)
    (intro_param : canonical_height_convergence) (h_intro_var_20 : height_parallelogram_law) (h_param_12 : reduction_positive_definite_matrix)
    (delta_mul_integral : lfunction_is_hasse) (hCoeff : local_root_bounds_and_continuity) (h_bound_25 : hasse_bound_local)
    (h_intro_6 : conductor_divides_level_valuation_height_bounds_5_3) (h_exists_8 : cusp_form_evaluation_bound) (h_intro_var_5 : height_lower_bound_c4_c6) :
    main_consequence_set_one := by
  intro K hK
  have hS := abc_inequality_implies_hall_conjecture_at_fifty hInt h_bound_10 hK
  have h_transfer_property := hSM h_left_kernel_4 intro_param
  have hL : canonical_height_lower_bound_valuation_height_bounds_5_2 (1 / (combined_bound_valuation_height_bounds_5_2 (K 49) : ℝ)) := h_intro_var_30 _ hS
  have field_ext_intro : linear_independent_height_bound_valuation_height_bounds_5 (k_height_function K) := hr_applied _ _ h_transfer_property h_intro_var_20 hL h_param_12
  have hA : derivative_bound_with_period_pair (k_combined_bound_fn K) :=
    analytic_bound _ _ _ _ _ delta_mul_integral hCoeff h_intro_6 hCB (h_applied_result K hK) h_transfer_property (intro_hyp_2 _ hS) field_ext_intro
  exact ⟨hA, hNB _ _ _ _ delta_mul_integral hCoeff h_bound_25 h_intro_6 h_coeff_bound_6 h_exists_8 h_2 hCB (h_applied_result K hK),
    h_extra_4 _ _ _ hA h_intro_var_5 h_transfer_property h_intro_var_20 hL h_param_12, field_ext_intro⟩

theorem conditional_main_result_with_sb (hSM : conditional_main_result_valuation_height_bounds_5) (hr_applied : level_dependent_point_reduction)
    (hSB : main_counting_bound_statement_valuation_height_bounds_5) (all_evals_vanish_4 : level_free_point_reduction_from_hypotheses)
    (h_2 : prime_bound_explicit) (hCB : derivative_lfunction_bound specialized_bound_function)
    (h_coeff_bound_6 : existence_small_period_lattice_point scaled_log_bound_valuation_height_bounds_5)
    (h_applied_result : ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) → weierstrass_period_lower_bound_valuation_height_bounds_5 (quadratic_bound_K K))
    (h_intro_var_30 : ∀ K : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → canonical_height_lower_bound_valuation_height_bounds_5_2 (inverse_combined_bound K))
    (intro_hyp_2 : ∀ K : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → torsion_subgroup_bounded (quadratic_bound_valuation_height_bounds_5 K))
    (hInt : abc_inequality_implies_abc_variant) (h_bound_10 : abc_implies_hall_with_radical) (h_left_kernel_4 : bounded_sixth_power_divisor)
    (intro_param : canonical_height_convergence) (h_intro_var_20 : height_parallelogram_law) (h_param_12 : reduction_positive_definite_matrix)
    (delta_mul_integral : lfunction_is_hasse) (hCoeff : local_root_bounds_and_continuity) (h_bound_25 : hasse_bound_local)
    (h_intro_6 : conductor_divides_level_valuation_height_bounds_5_3) (h_exists_8 : cusp_form_evaluation_bound) : main_consequence_set_two := by
  intro K hK
  have hS := abc_inequality_implies_hall_conjecture_at_fifty hInt h_bound_10 hK
  have h_transfer_property := hSM h_left_kernel_4 intro_param
  have hL : canonical_height_lower_bound_valuation_height_bounds_5_2 (1 / (combined_bound_valuation_height_bounds_5_2 (K 49) : ℝ)) := h_intro_var_30 _ hS
  have field_ext_intro : linear_independent_height_bound_valuation_height_bounds_5 (k_height_function K) := hr_applied _ _ h_transfer_property h_intro_var_20 hL h_param_12
  exact ⟨hSB _ _ _ _ _ _ _ delta_mul_integral hCoeff h_bound_25 h_intro_6 h_coeff_bound_6 h_exists_8 h_2 hCB (h_applied_result K hK) h_transfer_property
    (intro_hyp_2 _ hS) field_ext_intro, all_evals_vanish_4 _ _ h_transfer_property h_intro_var_20 hL h_param_12⟩

theorem main_result_f_consequence_set_three (hCA : modular_correspondence_conjunctive_bound)
    (h_field_ext_val : conjecture_K_bound) (h_mod_condition : main_consequence_set_one) (h_intro_22 : existence_of_period_pair_valuation_height_bounds_5_2)
    (delta_mul_integral : lfunction_is_hasse) (h_nonzero_leading_coeff : nonzero_leading_coeff_implies_newform_valuation_height_bounds_5_2) (h_intro_6 : conductor_divides_level_valuation_height_bounds_5_3)
    (h_transfer_2 : conductor_divides_discriminant_bound_valuation_height_bounds_5_2) : main_consequence_set_three := fun K hK hMod =>
  hCA _ _ h_intro_22 delta_mul_integral h_nonzero_leading_coeff h_intro_6 h_transfer_2 (h_field_ext_val K hK) (h_mod_condition K hK).1 hMod

end valuation_height_bounds_4
