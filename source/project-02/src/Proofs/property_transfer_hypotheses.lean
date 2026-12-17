import Proofs.support_weight_truncation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_4
open entropy_decomposition_determinant MvPolynomial

theorem graph_function_composition (hS : bounding_constant_existence_with_scaled_k) (hP : valuation_degree_coefficient_bounds) (main_result_instance_witt_vector_weight_filtration : log_bound_property_witt_vector_weight_filtration) (h_decomp_component : algebraic_independence_property_witt_vector_weight_filtration) (hK : p_adic_transfer_property_witt_vector_weight_filtration) (orbit_closure_filter : ℕ → ℕ)
    (hQ : function_satisfies_polynomial_property orbit_closure_filter) : finite_type_bound_property (squared_polynomial_bound orbit_closure_filter) := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J z ρ u g τ γ M left_kernel_of_one_minus_eps hz hρ hu hM h_main_3
  obtain ⟨hι', hκ', hφ', hn', hs', degree_le_2, from_membership⟩ := hS ι κ φ n s k hι hκ hφ hn hnk hs
  have hH : hilbert_nullstellensatz_core.diophantine_approximation_conditions s k (squared_polynomial_bound orbit_closure_filter k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have one_minus_eps_commutes_with_ad : orbit_closure_filter (scaled_k_pow8 k) + 1 ≤ squared_polynomial_bound orbit_closure_filter k := by
    unfold squared_polynomial_bound scaled_k_pow8
    calc orbit_closure_filter (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (orbit_closure_filter (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (10 ^ 4 * k ^ 8 * (orbit_closure_filter (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJ' : (((10 ^ 4 * k ^ 8 * (orbit_closure_filter (scaled_k_pow8 k) + 1)) ^ 2 : ℕ) : ℝ) ≤ J := left_kernel_of_one_minus_eps
  have h_pos_2 : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le one_minus_eps_commutes_with_ad) left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : ((orbit_closure_filter (scaled_k_pow8 k) : ℕ) : ℝ) ≤ four_times_k k * J := by
    have h1 : ((orbit_closure_filter (scaled_k_pow8 k) : ℕ) : ℝ) ≤ (squared_polynomial_bound orbit_closure_filter k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans one_minus_eps_commutes_with_ad
    have h2 : (1 : ℝ) ≤ four_times_k k := by exact_mod_cast (show 1 ≤ four_times_k k by unfold four_times_k; omega)
    exact h1.trans (left_kernel_of_one_minus_eps.trans (le_mul_of_one_le_left h_pos_2.le h2))
  obtain ⟨hτ', intertwining_structured_decomposition_partition_3, omega1_relation, rho_edge_bound⟩ := hP ι κ φ n s k hι hκ hφ hn hnk hs (squared_polynomial_bound orbit_closure_filter k) J z ρ u g τ γ M h_pos_2 hH hM h_main_3
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, cubic_diophantine_bound_for_helper_fn⟩ := hQ (index_type_v1 ι φ s) (index_type_v2 κ φ s) φ n s (scaled_k_pow8 k) hι' hκ' hφ' hn hn' hs'
    (four_times_k k * J) (conditional_index s) (fun j f => eval z (u j f)) g (weight_vector_witt_vector_weight_filtration n k τ u) (shifted_ratio k γ) (M' s z u M) j_squared_eq_neg_one hτ' intertwining_structured_decomposition_partition_3 omega1_relation rho_edge_bound
  obtain ⟨hrel, h_alg_indep_4⟩ := h_decomp_component ι κ φ n s k hι hκ hφ hn hnk hs (squared_polynomial_bound orbit_closure_filter k) (orbit_closure_filter (scaled_k_pow8 k)) J z ρ u g τ γ q hJ' one_minus_eps_commutes_with_ad hH hq norm_inv_two_rat_le_one
  obtain ⟨p, hp, prime_factor_data, hkp, h_forall_b_y⟩ := cubic_diophantine_bound_for_helper_fn (y' n k q J z u) (e' n k q J τ z u) (system_polynomials_witt_vector_weight_filtration n k τ ρ u)
    (main_result_instance_witt_vector_weight_filtration ι κ φ n s k hι hκ hφ hn hnk hs (squared_polynomial_bound orbit_closure_filter k) (orbit_closure_filter (scaled_k_pow8 k)) J z ρ u g τ γ q hJ' one_minus_eps_commutes_with_ad hH hq norm_inv_two_rat_le_one) hrel h_alg_indep_4
  refine ⟨p, hp, fun hd => prime_factor_data (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _), lt_trans degree_le_2 hkp, ?_⟩
  exact hK ι κ φ n s k hι hκ hφ hn hnk hs (squared_polynomial_bound orbit_closure_filter k) J z ρ u g τ γ q h_pos_2 hH p
    (fun h => prime_factor_data (Dvd.dvd.mul_right h _)) h_forall_b_y

theorem e_base (hS : bounding_constant_existence_with_scaled_k) (hP : valuation_degree_coefficient_bounds) (main_result_instance_witt_vector_weight_filtration : log_bound_property_witt_vector_weight_filtration) (h_decomp_component : algebraic_independence_property_witt_vector_weight_filtration) (hK : p_adic_transfer_property_witt_vector_weight_filtration) : bounded_height_framework.E.diophantine_approximation_main_4 :=
  fun orbit_closure_filter hQ => graph_function_composition hS hP main_result_instance_witt_vector_weight_filtration h_decomp_component hK orbit_closure_filter hQ

theorem e_with_Kc_Ks (hS : bounding_constant_existence_with_scaled_k) (hP : valuation_degree_coefficient_bounds) (main_result_instance_witt_vector_weight_filtration : log_bound_property_witt_vector_weight_filtration) (h_decomp_component : algebraic_independence_property_witt_vector_weight_filtration) (hKc : main_approximation_property_witt_vector_weight_filtration) (contrapositive_vanishing_witt_vector : contrapositive_vanishing) (hKs : main_theorem_implication_witt_vector_weight_filtration) :
    bounded_height_framework.E.diophantine_approximation_main_4 :=
  e_base hS hP main_result_instance_witt_vector_weight_filtration h_decomp_component (hKs hKc contrapositive_vanishing_witt_vector)

theorem e_with_BC_C (hS : bounding_constant_existence_with_scaled_k) (hP : valuation_degree_coefficient_bounds) (main_result_instance_witt_vector_weight_filtration : log_bound_property_witt_vector_weight_filtration) (h_decomp_component : algebraic_independence_property_witt_vector_weight_filtration) (h1 : main_truncation_properties) (h2 : ghost_map_properties_witt_vector_weight_filtration_2)
    (h3 : ghost_map_degree_estimate) (h4 : ghost_map_span_estimate) (h5 : existence_of_coefficient_decomposition_witt_vector_weight_filtration) (hBC : coefficient_power_membership) (h_c0_le_n : bounded_coefficients_inequalities_statement) (hC : truncation_ghost_implication_chain_two)
    (contrapositive_vanishing_witt_vector : contrapositive_vanishing) (hKs : main_theorem_implication_witt_vector_weight_filtration) : bounded_height_framework.E.diophantine_approximation_main_4 :=
  e_with_Kc_Ks hS hP main_result_instance_witt_vector_weight_filtration h_decomp_component (hC h1 h2 h3 h4 h5 hBC h_c0_le_n) contrapositive_vanishing_witt_vector hKs

theorem e_full_hypotheses (hS : bounding_constant_existence_with_scaled_k) (hP : valuation_degree_coefficient_bounds) (main_result_instance_witt_vector_weight_filtration : log_bound_property_witt_vector_weight_filtration) (h_decomp_component : algebraic_independence_property_witt_vector_weight_filtration) (h1 : main_truncation_properties) (h2 : ghost_map_properties_witt_vector_weight_filtration_2) (hB : coeff_support_intersection)
    (hW : witt_mul_support_property) (algebra_map_injective_3 : wit_poly_coefficient_identity) (h_poly_identity : wit_poly_support_bound_witt_vector_weight_filtration_2) (hRT : main_theorem_hypotheses_witt_vector_weight_filtration) (hBC : coefficient_power_membership) (wronskian_vanishing_membership : nonarchimedean_root_bounds)
    (h5 : existence_of_coefficient_decomposition_witt_vector_weight_filtration) (h_c0_le_n : bounded_coefficients_inequalities_statement) (hC : truncation_ghost_implication_chain_two) (contrapositive_vanishing_witt_vector : contrapositive_vanishing) (hKs : main_theorem_implication_witt_vector_weight_filtration) : bounded_height_framework.E.diophantine_approximation_main_4 :=
  e_with_Kc_Ks hS hP main_result_instance_witt_vector_weight_filtration h_decomp_component
    (hC h1 h2 (hRT h1 h2 hB hW algebra_map_injective_3 h_poly_identity) (wronskian_vanishing_membership h1 h2 hBC) h5 hBC h_c0_le_n) contrapositive_vanishing_witt_vector hKs

end bounded_height_framework.E.diophantine_approximation_main_4
