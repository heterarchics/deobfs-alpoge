module
public import Proofs.valuation_height_implication
public import Proofs.weierstrass_reduction_torsion
public import Proofs.lang_height_conjecture

@[expose] public section

namespace valuation_height_bounds_4

theorem sum_log_primes_height_bound_main (hH : height_axioms_bundle) (hF : doubling_proportional_to_map) (hC : duplication_gcd_divisibility)
    (hA : duplication_log_bound_valuation_height_bounds_5_2) (hI : height_polynomials_linearly_independent) (local_cont_diff_congruence_2 : linear_independence_implies_nonsingular)
    (valuation_descend : determinant_divisibility_bound_valuation_height_bounds_5) (hN : no_common_factor_at_bad_prime_valuation_height_bounds_5_2) (hU : conjunction_of_hypotheses_a_valuation_height_bounds_5)
    (hL : implies_padic_val_sum_inequality) (hP : main_implication_chain_valuation_height_bounds_5_6) : sum_log_primes_height_bound :=
  hypotheses_imply_valuation_height_bounds_5 hH hF hC hA hI local_cont_diff_congruence_2 valuation_descend hN (main_result_13 hU hL hP)

theorem good_reduction_conjunction_from_hypotheses (h0 : good_reduction_no_special_points) (h1 : good_implies_factorial_torsion)
    (h2 : good_implies_torsion_bound) (hB : good_reduction_main_conclusion) :
    bad_reduction_sum_nondegenerate ∧ factorial_smoothing_not_bad ∧ twelve_smoothing_not_bad :=
  hB h0 (h1 h0) (h2 h0)

theorem canonical_height_lower_bound_log_max_valuation_height_bounds_5_2 (hH : height_axioms_bundle) (hF : doubling_proportional_to_map) (hC : duplication_gcd_divisibility)
    (hA : duplication_log_bound_valuation_height_bounds_5_2) (hI : height_polynomials_linearly_independent) (local_cont_diff_congruence_2 : linear_independence_implies_nonsingular)
    (valuation_descend : determinant_divisibility_bound_valuation_height_bounds_5) (hN : no_common_factor_at_bad_prime_valuation_height_bounds_5_2) (hU : conjunction_of_hypotheses_a_valuation_height_bounds_5)
    (hL : implies_padic_val_sum_inequality) (hP : main_implication_chain_valuation_height_bounds_5_6) (approx_spec_factorization : alternative_implication_chain_valuation_height_bounds_5_2)
    (h0 : good_reduction_no_special_points) (h1 : good_implies_factorial_torsion) (h2 : good_implies_torsion_bound)
    (hB : good_reduction_main_conclusion) (hS : log_primes_from_hypotheses) (hE : auxiliary_conclusions_bundle)
    (h_k_exists : final_step_to_main) : implies_canonical_height_lower_bound_log_max :=
  have h_local_analytic_frac := good_reduction_conjunction_from_hypotheses h0 h1 h2 hB
  hypotheses_imply_canonical_height_lower_bound_log_max hH (approx_spec_factorization hH.1 hF hC hA)
    (sum_log_primes_height_bound_main hH hF hC hA hI local_cont_diff_congruence_2 valuation_descend hN hU hL hP) h_local_analytic_frac.1 h_local_analytic_frac.2.1 h_local_analytic_frac.2.2 hS
    hE h_k_exists

theorem canonical_height_lower_bound_log_disc_valuation_height_bounds_5_2 (hH : height_axioms_bundle) (hF : doubling_proportional_to_map) (hC : duplication_gcd_divisibility)
    (hA : duplication_log_bound_valuation_height_bounds_5_2) (hI : height_polynomials_linearly_independent) (local_cont_diff_congruence_2 : linear_independence_implies_nonsingular)
    (valuation_descend : determinant_divisibility_bound_valuation_height_bounds_5) (hN : no_common_factor_at_bad_prime_valuation_height_bounds_5_2) (hU : conjunction_of_hypotheses_a_valuation_height_bounds_5)
    (hL : implies_padic_val_sum_inequality) (hP : main_implication_chain_valuation_height_bounds_5_6) (approx_spec_factorization : alternative_implication_chain_valuation_height_bounds_5_2)
    (h0 : good_reduction_no_special_points) (h1 : good_implies_factorial_torsion) (h2 : good_implies_torsion_bound)
    (hB : good_reduction_main_conclusion) (hS : log_primes_from_hypotheses) (hE : auxiliary_conclusions_bundle)
    (h_k_exists : final_step_to_main) (hD : final_implication_valuation_height_bounds_5_2) : implies_canonical_height_lower_bound_log_disc :=
  and_imply
    (canonical_height_lower_bound_log_max_valuation_height_bounds_5_2 hH hF hC hA hI local_cont_diff_congruence_2 valuation_descend hN hU hL hP approx_spec_factorization h0 h1 h2 hB hS hE h_k_exists) hD

theorem uniform_bounded_torsion_valuation_height_bounds_5_2 (hH : height_axioms_bundle) (hF : doubling_proportional_to_map) (hC : duplication_gcd_divisibility)
    (hA : duplication_log_bound_valuation_height_bounds_5_2) (hI : height_polynomials_linearly_independent) (local_cont_diff_congruence_2 : linear_independence_implies_nonsingular)
    (valuation_descend : determinant_divisibility_bound_valuation_height_bounds_5) (hN : no_common_factor_at_bad_prime_valuation_height_bounds_5_2) (hU : conjunction_of_hypotheses_a_valuation_height_bounds_5)
    (hL : implies_padic_val_sum_inequality) (hP : main_implication_chain_valuation_height_bounds_5_6) (approx_spec_factorization : alternative_implication_chain_valuation_height_bounds_5_2)
    (h0 : good_reduction_no_special_points) (h1 : good_implies_factorial_torsion) (h2 : good_implies_torsion_bound)
    (hB : good_reduction_main_conclusion) (hS : log_primes_from_hypotheses) (hT : main_hypotheses_imply_bounded_order)
    (h_left_kernel_4 : group_iso_under_scaling) (h_nonvanishing_frame : exists_minimal_form) (evaluate_at_infty : iso_and_minimal_imply_bounded_order) :
    implies_uniform_bounded_torsion :=
  have h_local_analytic_frac := good_reduction_conjunction_from_hypotheses h0 h1 h2 hB
  full_hypotheses_imply hH (approx_spec_factorization hH.1 hF hC hA)
    (sum_log_primes_height_bound_main hH hF hC hA hI local_cont_diff_congruence_2 valuation_descend hN hU hL hP) h_local_analytic_frac.1 h_local_analytic_frac.2.1 h_local_analytic_frac.2.2 hS
    hT h_left_kernel_4 h_nonvanishing_frame evaluate_at_infty

theorem uniform_bounded_torsion_finset_valuation_height_bounds_5_2 (hH : height_axioms_bundle) (hF : doubling_proportional_to_map)
    (hC : duplication_gcd_divisibility) (hA : duplication_log_bound_valuation_height_bounds_5_2) (hI : height_polynomials_linearly_independent) (local_cont_diff_congruence_2 : linear_independence_implies_nonsingular)
    (valuation_descend : determinant_divisibility_bound_valuation_height_bounds_5) (hN : no_common_factor_at_bad_prime_valuation_height_bounds_5_2) (hU : conjunction_of_hypotheses_a_valuation_height_bounds_5)
    (hL : implies_padic_val_sum_inequality) (hP : main_implication_chain_valuation_height_bounds_5_6) (approx_spec_factorization : alternative_implication_chain_valuation_height_bounds_5_2)
    (h0 : good_reduction_no_special_points) (h1 : good_implies_factorial_torsion) (h2 : good_implies_torsion_bound)
    (hB : good_reduction_main_conclusion) (hS : log_primes_from_hypotheses) (hT : main_hypotheses_imply_bounded_order)
    (h_left_kernel_4 : group_iso_under_scaling) (h_nonvanishing_frame : exists_minimal_form) (evaluate_at_infty : iso_and_minimal_imply_bounded_order)
    (h_param_5 : descent_imply_target_valuation_height_bounds_5_2) : implies_uniform_bounded_torsion_finset :=
  and_field_imply
    (uniform_bounded_torsion_valuation_height_bounds_5_2 hH hF hC hA hI local_cont_diff_congruence_2 valuation_descend hN hU hL hP approx_spec_factorization h0 h1 h2 hB hS
      hT h_left_kernel_4 h_nonvanishing_frame evaluate_at_infty) hF h_param_5

theorem bounded_integer_points (hH : height_axioms_bundle) (hF : doubling_proportional_to_map)
    (hC : duplication_gcd_divisibility) (hA : duplication_log_bound_valuation_height_bounds_5_2) (hI : height_polynomials_linearly_independent) (local_cont_diff_congruence_2 : linear_independence_implies_nonsingular)
    (valuation_descend : determinant_divisibility_bound_valuation_height_bounds_5) (hN : no_common_factor_at_bad_prime_valuation_height_bounds_5_2) (hU : conjunction_of_hypotheses_a_valuation_height_bounds_5)
    (hL : implies_padic_val_sum_inequality) (hP : main_implication_chain_valuation_height_bounds_5_6) (approx_spec_factorization : alternative_implication_chain_valuation_height_bounds_5_2)
    (h0 : good_reduction_no_special_points) (h1 : good_implies_factorial_torsion) (h2 : good_implies_torsion_bound)
    (hB : good_reduction_main_conclusion) (hS : log_primes_from_hypotheses) (hE : auxiliary_conclusions_bundle)
    (h_k_exists : final_step_to_main) (hT : main_hypotheses_imply_bounded_order)
    (h_left_kernel_4 : group_iso_under_scaling) (h_nonvanishing_frame : exists_minimal_form) (evaluate_at_infty : iso_and_minimal_imply_bounded_order)
    (h_param_5 : descent_imply_target_valuation_height_bounds_5_2) (hInt : multiple_hypotheses_imply_final_valuation_height_bounds_5_2) : implies_bounded_integer_points :=
  final_implication_valuation_height_bounds_5_3 hH (approx_spec_factorization hH.1 hF hC hA)
    (canonical_height_lower_bound_log_max_valuation_height_bounds_5_2 hH hF hC hA hI local_cont_diff_congruence_2 valuation_descend hN hU hL hP approx_spec_factorization h0 h1 h2 hB hS hE h_k_exists)
    (uniform_bounded_torsion_finset_valuation_height_bounds_5_2 hH hF hC hA hI local_cont_diff_congruence_2 valuation_descend hN hU hL hP approx_spec_factorization h0 h1 h2 hB hS
      hT h_left_kernel_4 h_nonvanishing_frame evaluate_at_infty h_param_5) hInt

theorem lang_implication_from_height_axioms (hH : height_axioms_bundle) (hF : doubling_proportional_to_map)
    (hC : duplication_gcd_divisibility) (hA : duplication_log_bound_valuation_height_bounds_5_2) (hI : height_polynomials_linearly_independent) (local_cont_diff_congruence_2 : linear_independence_implies_nonsingular)
    (valuation_descend : determinant_divisibility_bound_valuation_height_bounds_5) (hN : no_common_factor_at_bad_prime_valuation_height_bounds_5_2) (hU : conjunction_of_hypotheses_a_valuation_height_bounds_5)
    (hL : implies_padic_val_sum_inequality) (hP : main_implication_chain_valuation_height_bounds_5_6) (approx_spec_factorization : alternative_implication_chain_valuation_height_bounds_5_2)
    (h0 : good_reduction_no_special_points) (h1 : good_implies_factorial_torsion) (h2 : good_implies_torsion_bound)
    (hB : good_reduction_main_conclusion) (hS : log_primes_from_hypotheses) (hE : auxiliary_conclusions_bundle)
    (h_k_exists : final_step_to_main) (hSM : isogeny_to_height_implication) (hM : bounded_sixth_power_divisor)
    (hV : variable_change_additive_map_valuation_height_bounds_5_3) (h_periodic_affine : height_shift_bounded)
    (hMin : combined_height_bound_implication_valuation_height_bounds_5_2) : lang_implication :=
  lang_conjecture_main
    (canonical_height_lower_bound_log_max_valuation_height_bounds_5_2 hH hF hC hA hI local_cont_diff_congruence_2 valuation_descend hN hU hL hP approx_spec_factorization h0 h1 h2 hB hS hE h_k_exists)
    hSM hM hV hH h_periodic_affine hMin

end valuation_height_bounds_4
