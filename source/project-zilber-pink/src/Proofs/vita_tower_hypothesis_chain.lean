import Proofs.valuation_approximation

noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

theorem e_implies (hE : existence_of_smooth_structure) (hL : construction_with_parameters) (hA : main_log_inequality_prop) : existence_of_witness_prop_approximation_framework_3 := by
  intro A d c₀ M hc hM n J left_kernel_of_one_minus_eps
  obtain ⟨h0, h1, h2, h3⟩ := hA M n J left_kernel_of_one_minus_eps
  have m1 : n ≤ mem_sup_iff_sub_mul M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have double_poly_map : 10 ≤ mem_sup_iff_sub_mul M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have ad_J_is_idempotent_cubed : M ≤ mem_sup_iff_sub_mul M n := le_max_right _ _
  have galois_division_valuation : (2 : ℝ) ≤ (mem_sup_iff_sub_mul M n : ℝ) := by exact_mod_cast (show 2 ≤ mem_sup_iff_sub_mul M n by omega)
  have transfer_integral_closure : c₀ ≤ (mem_sup_iff_sub_mul M n : ℝ) := hM.trans (by exact_mod_cast ad_J_is_idempotent_cubed)
  have lifts := hL d c₀ hc n 10 (mem_sup_iff_sub_mul M n) (coefficient_sum_norm M n) (W_divisibility_four n) 2 J le_rfl m1 double_poly_map galois_division_valuation transfer_integral_closure le_rfl le_rfl h1 h2
  obtain ⟨W, hW, hb, hC, hc'⟩ := hE d c₀ n (coefficient_sum_norm M n) (composite_bound_approximation_framework M n) J hc (h3 c₀ hM) lifts
  refine ⟨W, hW, hc', hb, hC, ?_⟩
  show spec_condition_a ≤ Real.log W.J
  rw [hW]
  exact h0

theorem multi_hypothesis_implies_set_extension (h : main_conditional_chain) (i : prime_approx_conditional_approximation_framework) (ii : hypothesis_implies_approximation_diophantine_sieve_construction) (h_zeta_bound_2 : hypothesis_implies_zeta_bound_diophantine_sieve_construction_2) (inv_apply_2 : character_sum_properties) (k : witness_parameter_bounds_prop)
    (w : power_inequality_prop_approximation_framework) (l : sieve_existence_proposition) (c : multilinear_sum_bound_prop) : set_extension_property :=
  h (i w) (ii l) (h_zeta_bound_2 c) inv_apply_2 k

theorem large_hypothesis_conjunction_result (bound_iterated : approximation_monotone_in_denominator_approximation_framework) (k_leq_R_bound : mul_valuation_rule) (card_le_two_pow_T : add_valuation_rule) (block_matrix_assembly : pow_valuation_rule) (le_two_pow_T : sqrt_valuation_rule) (poly_struct_invariance : integer_valuation_approximation_framework) (p_adic_quotient_comp : sum_valuation_bound_approximation_framework)
    (m1 : smooth_number_monotone_approximation_framework) (double_poly_map : smooth_number_additive_approximation_framework) (ad_J_is_idempotent_cubed : smooth_number_scalar_approximation_framework) (galois_division_valuation : smooth_number_nonempty_approximation_framework) (transfer_integral_closure : smooth_number_zero_approximation_framework) (galois_analytic_div : smooth_number_log_bound)
    (stabilizer_axioms : smooth_number_unit_coprime) (w_of_EE_identity : existence_of_smooth_structure) (w_of_WEx_identity : construction_with_parameters) (W_cubed_zero : main_log_inequality_prop) (p_adic_prime_nonzero : main_conditional_chain) (l1 : sieve_existence_proposition)
    (choice_q_H_pi_bound : multilinear_sum_bound_prop) (m_divisible_by_three : power_inequality_prop_approximation_framework) (choice_cp_log_q_bound : witness_parameter_bounds_prop) (e1 : prime_approx_conditional_approximation_framework) (e2 : hypothesis_implies_approximation_diophantine_sieve_construction) (g_inverse_lipschitz : hypothesis_implies_zeta_bound_diophantine_sieve_construction_2) (eventually_property_c_at_top : character_sum_properties)
    (subgroup_finiteness_property_base : sieve_error_bounds) : all_hypotheses_conjunction_approximation_framework :=
  ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance, p_adic_quotient_comp, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, transfer_integral_closure, galois_analytic_div, stabilizer_axioms, e_implies w_of_EE_identity w_of_WEx_identity W_cubed_zero, multi_hypothesis_implies_set_extension p_adic_prime_nonzero e1 e2 g_inverse_lipschitz eventually_property_c_at_top choice_cp_log_q_bound m_divisible_by_three l1 choice_q_H_pi_bound, subgroup_finiteness_property_base⟩

end bounded_height_framework.E
