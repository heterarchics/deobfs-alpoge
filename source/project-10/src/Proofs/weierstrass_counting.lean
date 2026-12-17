module
public import Proofs.multiplicative_function_conjectures
public import Proofs.singular_weierstrass_reduction
public import Proofs.abc_diophantine_approximation

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open diophantine_approximation_height_bounds valuation_height_bounds_4.abc_discriminant_gcd

theorem coefficient_comparison {C₁ C₂ : ℕ → ℕ} (h₁ : cardinality_bound_with_z_parameter C₁)
    (h₂ : cardinality_bound_nonzero_norm_exponent C₂) (h_intro_23 : lattice_point_count_bound_abc_discriminant_gcd) (prime_power_bound : prime_power_of_two_subexponential_abc_discriminant_gcd_3) (evaluate_at_onepoint : set_finiteness)
    (valuation_bounds_3 : discriminant_factorization_property_weierstrass_curve_modular_arithmetic) (h_approx_update : approximation_error_bound_weierstrass_curve_modular_arithmetic) (h_bound_3 : sum_asymptotic_formula)
    (h_nonvanishing_frame : pair_decomposition_property) (h_intro_var_13 : counting_bound_under_hypotheses) (h_pair_height : decomposition_implies_restricted_bound) (decomp_prime_bound : decomposition_implies_prime_bound)
    (h_param_5 : cardinality_formula_under_hypotheses) : cardinality_asymptotic_formula C₁ C₂ :=
  h_param_5 h_approx_update h_bound_3 evaluate_at_onepoint (decomp_prime_bound h_nonvanishing_frame prime_power_bound) C₁ C₂
    (h_pair_height h_nonvanishing_frame C₁ C₂ (h_intro_var_13 valuation_bounds_3 h_intro_23 C₁ C₂ h₁ h₂))

theorem conditional_counting_theorem (h₁ : card_bound_derived_from_k_and_c) (h₂ : nonzero_bound_derived_from_k_and_c)
    (h_aux_4 : ∀ C₁ C₂, cardinality_bound_with_z_parameter C₁ → cardinality_bound_nonzero_norm_exponent C₂ → cardinality_asymptotic_formula C₁ C₂)
    (h_intro_23 : lattice_point_count_bound_abc_discriminant_gcd) (h_change_vars : volume_asymptotic_formula) (hCoeff : prop_euler_product_approximation) (h_zero_locus_line : cubic_counting_under_hypothesis)
    (h_param_5 : prop_implication_g_weierstrass_curve_modular_arithmetic_2) : main_counting_theorem_statement :=
  fun K C hK hC => h_param_5 hCoeff h_change_vars _ _ (h₂ K C hK hC) (h_zero_locus_line h_intro_23 _ (h₁ K C hK hC))
    (h_aux_4 _ _ (h₁ K C hK hC) (h₂ K C hK hC))

theorem derive_weierstrass_curve_modular_arithmetic_2 (h : main_counting_theorem_statement)
    (h_range_membership : stable_mod_p_for_p_2_3 local_conductor_of_pair) (h_b_ij_expand : bijection_integer_pairs_to_bounded_conductor_curves) :
    effective_error_bound_from_sequences := by
  intro K C hK hC n X hX
  obtain ⟨hfin, hb⟩ := h K C hK hC local_conductor_of_pair h_range_membership n X hX
  have himage := (h_b_ij_expand X).image_eq
  refine ⟨himage ▸ hfin.image _, ?_⟩
  rw [← himage, (h_b_ij_expand X).injOn.ncard_image]
  exact hb

theorem epsilon_error_bound_derivation (h : effective_error_bound_from_sequences) : implies_epsilon_error_bound := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := exists_K_satisfying hA
  obtain ⟨C, hC⟩ := exists_C_satisfying hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨global_bound_expression (amplified_bound_n K C) (bound_with_offset (amplified_bound_n K C)) n, fun X hX => ?_⟩
  obtain ⟨hfin, hb⟩ := h K C hK hC n X hX
  refine ⟨hfin, hb.trans ?_⟩
  gcongr

theorem derive_weierstrass_curve_modular_arithmetic_3 (h : implies_epsilon_error_bound) (hPos : multipliable_positive_constant_property)
    (h_range_membership : stable_mod_p_for_p_2_3 local_conductor_of_pair) (h_asymptotic_implication : prop_implication_counting_asymptotic) :
    implies_asymptotic_equivalence :=
  fun hA hC => h_asymptotic_implication (hPos local_conductor_of_pair h_range_membership).2 (h hA hC)

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
