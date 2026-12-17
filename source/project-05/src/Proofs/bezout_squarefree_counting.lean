module
public import Proofs.squarefree_counting_bound

@[expose] public section

namespace valuation_height_bounds_4.residue_field_derivations

theorem bezout_root_count_to_approximation_bound (h_bezout : bezout_bound_for_separable_polynomial)
    (hroots : root_count_bound_from_bezout) (hmid : prime_square_divisor_counting) (h_claim : set_covering_inequality)
    (hbounds : auxiliary_polynomial_degree_and_coefficient_bound) (hsep : separability_preserved_by_auxiliary_construction)
    (h_vanishing_graded : main_implication_chain_one_local_density_root_counting_2) (local_density_root_counting : main_implication_chain_two_local_density_root_counting)
    (h_intro_var_2 : coprime_count_error_bound) (htail : main_implication_chain_three_local_density_root_counting_3)
    (htop : main_implication_chain_four_local_density_root_counting) : approximation_bound_from_K :=
  htop (local_density_root_counting h_bezout hroots) h_intro_var_2 (htail h_bezout hmid h_claim (h_vanishing_graded hbounds hsep))

theorem bezout_root_count_to_no_kth_power (h_bezout : bezout_bound_for_separable_polynomial)
    (hroots : root_count_bound_from_bezout) (ideal_restriction_norm_bound : main_implication_chain_five_local_density_root_counting_3) :
    no_kth_power_root_bound :=
  ideal_restriction_norm_bound h_bezout hroots

theorem approximation_and_no_kth_power_to_kth_power_free (h_rho_short : approximation_bound_from_K)
    (ideal_restriction_norm_bound : no_kth_power_root_bound) (sieve_nonzero_cond : main_implication_chain_six_local_density_root_counting_3) :
    kth_power_free_from_K :=
  sieve_nonzero_cond h_rho_short ideal_restriction_norm_bound

theorem approximation_and_six_over_pi2_to_squarefree_counting (h_rho_short : approximation_bound_from_K)
    (complex_sign_to_zmod2 : singular_series_density_at_two_equals_six_over_pi_squared_local_density_root_counting) (hsq : implication_approximation_to_squarefree_counting) :
    squarefree_counting_from_K :=
  hsq h_rho_short complex_sign_to_zmod2

theorem squarefree_counting_implies_bound_from_K (hsq : squarefree_counting_from_K)
    (house_one_le_one_house_function_and_theta_polynomials : implication_squarefree_counting_to_squarefree_bound) : squarefree_from_K_bound :=
  house_one_le_one_house_function_and_theta_polynomials hsq

end valuation_height_bounds_4.residue_field_derivations
