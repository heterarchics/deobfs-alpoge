import Proofs.valuation_approximation_4

noncomputable section
namespace bounded_height_framework_2.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

theorem e_implies (hE : existence_of_smooth_structure) (hL : construction_with_parameters) (hA : main_log_inequality_prop) : existence_of_witness_prop_approximation_framework_3 := by
  intro A d c₀ M hc hM n J left_kernel_of_one_minus_eps
  obtain ⟨h0, h1, h2, h3⟩ := hA M n J left_kernel_of_one_minus_eps
  have m1 : n ≤ threshold_max_approximation_framework M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have rho_inv_mul_eq_one : 10 ≤ threshold_max_approximation_framework M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have implication_chain_14 : M ≤ threshold_max_approximation_framework M n := le_max_right _ _
  have galois_division_valuation : (2 : ℝ) ≤ (threshold_max_approximation_framework M n : ℝ) := by exact_mod_cast (show 2 ≤ threshold_max_approximation_framework M n by omega)
  have transfer_integral_closure : c₀ ≤ (threshold_max_approximation_framework M n : ℝ) := hM.trans (by exact_mod_cast implication_chain_14)
  have lifts := hL d c₀ hc n 10 (threshold_max_approximation_framework M n) (coefficient_sum_norm M n) (power_of_two_bound_approximation_framework n) 2 J le_rfl m1 rho_inv_mul_eq_one galois_division_valuation transfer_integral_closure le_rfl le_rfl h1 h2
  obtain ⟨W, hW, hb, hC, hc'⟩ := hE d c₀ n (coefficient_sum_norm M n) (composite_bound_approximation_framework M n) J hc (h3 c₀ hM) lifts
  refine ⟨W, hW, hc', hb, hC, ?_⟩
  show spec_condition_a ≤ Real.log W.J
  rw [hW]
  exact h0

theorem multi_hypothesis_implies_set_extension (h : main_conditional_chain) (i : prime_approx_conditional_approximation_framework) (ii : hypothesis_implies_approximation_diophantine_sieve_construction) (h_zeta_bound : hypothesis_implies_zeta_bound_diophantine_sieve_construction_2) (term_inv : character_sum_properties) (k : witness_parameter_bounds_prop)
    (w : power_inequality_prop_approximation_framework) (l : sieve_existence_proposition) (c : multilinear_sum_bound_prop) : set_extension_property :=
  h (i w) (ii l) (h_zeta_bound c) term_inv k

theorem large_hypothesis_conjunction_result (box_power : approximation_monotone_in_denominator_approximation_framework) (box_scalar_multiple : mul_valuation_rule) (card_le_two_pow_threshold : add_valuation_rule) (complex_expression_le_bound : pow_valuation_rule) (bound_le_two_pow_threshold : sqrt_valuation_rule) (poly_struct_invariance : integer_valuation_approximation_framework) (p_adic_quotient_comp : sum_valuation_bound_approximation_framework)
    (m1 : smooth_number_monotone_approximation_framework) (rho_inv_mul_eq_one : smooth_number_additive_approximation_framework) (implication_chain_14 : smooth_number_scalar_approximation_framework) (galois_division_valuation : smooth_number_nonempty_approximation_framework) (transfer_integral_closure : smooth_number_zero_approximation_framework) (galois_analytic_div : smooth_number_log_bound)
    (stabilizer_axioms : smooth_number_unit_coprime) (period_matrix_col0 : existence_of_smooth_structure) (period_matrix_col1 : construction_with_parameters) (third_moment_residual : main_log_inequality_prop) (integral_operator_analytic : main_conditional_chain) (l1 : sieve_existence_proposition)
    (sum_type_cardinality_bound : multilinear_sum_bound_prop) (H1_pi_plus_terms_le_exp_T : power_inequality_prop_approximation_framework) (cp_log_q_times_H1_pi_le_q_times : witness_parameter_bounds_prop) (e1 : prime_approx_conditional_approximation_framework) (e2 : hypothesis_implies_approximation_diophantine_sieve_construction) (phi_preserves_sum_condition : hypothesis_implies_zeta_bound_diophantine_sieve_construction_2) (bounded_rational_projection_from_linear_map : character_sum_properties)
    (compact_support_fderiv_norm : sieve_error_bounds) : all_hypotheses_conjunction_approximation_framework :=
  ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, m1, rho_inv_mul_eq_one, implication_chain_14, galois_division_valuation, transfer_integral_closure, galois_analytic_div, stabilizer_axioms, e_implies period_matrix_col0 period_matrix_col1 third_moment_residual, multi_hypothesis_implies_set_extension integral_operator_analytic e1 e2 phi_preserves_sum_condition bounded_rational_projection_from_linear_map cp_log_q_times_H1_pi_le_q_times H1_pi_plus_terms_le_exp_T l1 sum_type_cardinality_bound, compact_support_fderiv_norm⟩

end bounded_height_framework_2.E
