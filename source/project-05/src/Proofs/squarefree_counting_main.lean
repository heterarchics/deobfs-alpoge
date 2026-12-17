module
public import Proofs.density_bound_content_one

@[expose] public section

namespace valuation_height_bounds_4

theorem main_construction_from_periodicity_and_roots (H_product_rule : polynomial_density_convergence)
    (zmod_val_cast_eq : polynomial_density_exact_formula_local_density_root_counting_3) (hper : periodic_set_counting_bound) (h_intro_var_2 : chain_to_squarefree_polynomial)
    (h_bezout : bezout_separable_polynomial_local_density_root_counting) (hroots : root_count_bound_from_bezout) (hmid : implication_root_bound_to_counting)
    (h_claim : set_covering_inequality) (h_vanishing_graded : implies_polynomial_value_lower_bound_to_root_growth) (htail : conjunction_implies_separable_polynomial_property)
    (h_tail : polynomial_degree_bound_property) (htop : separable_polynomial_chain_three_implies_four) :
    implies_polynomial_value_lower_bound_to_power_divisibility := fun delta_bound_hypothesis =>
  htop (h_intro_var_2 H_product_rule zmod_val_cast_eq hper) h_tail (htail h_bezout (hmid hroots) h_claim (h_vanishing_graded delta_bound_hypothesis))

theorem positivity_via_bezout_and_root_bounds (h_bezout : bezout_separable_polynomial_local_density_root_counting)
    (hroots : root_count_bound_from_bezout) (hpos : bezout_and_root_count_implies_power_divisibility_iff) :
    power_divisibility_iff_no_prime_power_root_local_density_root_counting :=
  hpos h_bezout hroots

theorem convergence_or_bound_from_divisibility (h_rho_short : implies_polynomial_value_lower_bound_to_power_divisibility)
    (hpos : power_divisibility_iff_no_prime_power_root_local_density_root_counting) (hinf : power_divisibility_chain_two_implies_third) :
    implication_a_to_b_local_density_root_counting := fun delta_bound_hypothesis =>
  hinf (h_rho_short delta_bound_hypothesis) hpos

theorem squarefree_counting_from_density_and_pi_squared (h_rho_short : implies_polynomial_value_lower_bound_to_power_divisibility)
    (complex_sign_to_zmod2 : singular_series_density_at_two_equals_six_over_pi_squared_local_density_root_counting) (hsq : singular_series_six_over_pi_squared_chain) :
    implication_a_to_squarefree_counting := fun delta_bound_hypothesis =>
  hsq (h_rho_short delta_bound_hypothesis) complex_sign_to_zmod2

theorem extended_main_theorem_to_squarefree_polynomial (H_product_rule : polynomial_density_convergence)
    (zmod_val_cast_eq : polynomial_density_exact_formula_local_density_root_counting_3) (hper : periodic_set_counting_bound) (h_intro_var_2 : chain_to_squarefree_polynomial)
    (h_bezout : bezout_separable_polynomial_local_density_root_counting) (hroots : root_count_bound_from_bezout) (hmid : implication_root_bound_to_counting)
    (h_claim : set_covering_inequality) (h_finite_submodule_base : schmidt_subspace_bound_valuation_height_bounds_5_3) (helim : lifting_to_renamed_polynomial)
    (h_subspace_implies_bound : subspace_implies_mixed_bound_valuation_height_bounds_5_2) (reduce_polynomial_identity_to_S : lifting_mixed_implies_induction)
    (h_induction_implies : induction_implies_all) (h_subadditive : valuation_bound_from_discriminant_valuation_height_bounds_5)
    (h_covering_3 : irreducible_factor_valuation_existence) (h_prior_result : prior_result_implies_approximation) (h_log_height_sum : height_bound_from_minimal_polynomial)
    (h_hypothesis : discriminant_bound_from_minimal_polynomial) (h_rho_short : main_theorem_univariate)
    (h_local_density : main_theorem_univariate_density) (squarefree_factorization_3 : multivariate_squarefree_factorization)
    (hsep : multivariate_bezout_step) (h_squarefree_full : multivariate_induction_chain_proposition)
    (htail : squarefree_result_by_induction) (htop : final_conclusion_proposition) :
    implication_b_to_squarefree_polynomial := fun has_deriv_at_smul_single =>
  htop (h_intro_var_2 H_product_rule zmod_val_cast_eq hper)
    (htail (h_squarefree_full (h_induction_implies (reduce_polynomial_identity_to_S helim (h_subspace_implies_bound h_finite_submodule_base)))
      (h_local_density (hmid hroots) h_claim
        (h_rho_short h_subadditive h_covering_3 (h_prior_result has_deriv_at_smul_single) h_log_height_sum h_hypothesis))
      squarefree_factorization_3 (hsep h_bezout)))

end valuation_height_bounds_4
